// An independent incidence checker. Compile with a C++17 compiler.
// Reads a stream of schedules, frames, or incomplete schedules.
// Every point and both orientations of every pair are counted exactly.
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

void test(bool b, const string& reason) {
    if (!b) throw runtime_error(reason);
}

int number() {
    int n = 0;
    test(bool(cin >> n), "truncated data");
    return n;
}

int audit() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string kind, id;
    map<string,pair<int,int64_t>> res;
    set<string> names;
    int64_t npairs = 0;
    while (cin >> kind) {
        test(bool(cin >> id) && names.insert(id).second, "duplicate or missing label");
        bool panel = kind == "frame";
        bool hole = kind == "hole";
        bool full = kind == "direct" || kind == "built" || kind == "base";
        int a = number();
        test((panel && a >= 4) || (full && a == 1) || (hole && a == 2), id + " group count");
        vector<int> w(a), s(a), group, omitted;
        vector<bool> marked;
        for (int &d : w) {
            d = number();
            test(d > 0 && (!panel || d % 2 == 0), id + " width");
        }
        for (int i = 0; i < a; ++i) {
            s[i] = number();
            test(0 <= s[i] && s[i] <= w[i], id + " mark count");
            for (int j = 0; j < w[i]; ++j) {
                group.push_back(i);
                marked.push_back(j < s[i]);
            }
            for (int j = 0; j < w[i]/2; ++j) omitted.push_back(i);
        }
        int v = int(group.size());
        if (full) {
            test(v % 6 == 3 && s[0] > 0 && s[0] <= (v-1)/2, id + " orders");
            test(s[0] % 6 == 1 || s[0] % 6 == 3, id + " subsystem");
        }
        if (hole) test(w[0] % 6 == 0 && w[1] % 6 == 3, id + " hole");
        vector<vector<unsigned char>> seen(v,vector<unsigned char>(v));
        int64_t n = 0;
        for (int gap : omitted) {
            vector<int> flags(v);
            int l = number();
            test(0 <= l && l <= v/3, id + " class length");
            for (int j = 0; j < l; ++j) {
                int p[] = {number(), number(), number()}, z = 0;
                for (int x : p) {
                    test(0 <= x && x < v && ++flags[x] == 1, id + " point occurrence");
                    z += marked[x];
                }
                test(z != 2, id + " closure");
                for (int x : p) for (int y : p) if (x != y)
                    test(++seen[x][y] == 1, id + " duplicate pair");
                n += 3;
            }
            for (int x = 0; x < v; ++x) {
                bool expected = panel ? group[x] != gap : !(hole && gap == 1 && group[x] == 1);
                test(flags[x] == int(expected), id + " class");
            }
        }
        for (int x = 0; x < v; ++x) for (int y = 0; y < v; ++y) {
            bool expected = panel ? group[x] != group[y] :
                (x != y && !(hole && group[x] == 1 && group[y] == 1));
            if (seen[x][y] != int(expected)) throw runtime_error(id + " pair multiplicity");
        }
        ++res[kind].first;
        res[kind].second += n;
        npairs += n;
    }
    test(!res.empty() && cin.eof(), "invalid or empty file");
    for (const auto& r : res)
        cout << r.first << "  " << r.second.first << " designs  " << r.second.second << " pairs\n";
    cout << "Total  " << names.size() << " designs  " << npairs << " pairs\n";
    return 0;
}

int main() {
    try {
        return audit();
    } catch (const exception &e) {
        cerr << "FAIL  " << e.what() << '\n';
        return 1;
    }
}
