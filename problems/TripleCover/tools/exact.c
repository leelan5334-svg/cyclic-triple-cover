/* Ascending subset search for three different residues. No theorem constants.
   Each bit of reflected is t-x for an already chosen x. The next choice i
   forbids precisely the remaining t-x-i. All masks use 1..63 bits. */
typedef unsigned long long word;
_Static_assert(sizeof(word) == 8, "Requires 64-bit unsigned long long");
typedef struct {
    unsigned n;
    word mask, answer, visits, add[64];
} search_t;

static int visit(search_t *s, unsigned need, word left, word reflected, word chosen) {
    ++s->visits;
    if (!need) {
        s->answer = chosen;
        return 1;
    }
    while ((unsigned)__builtin_popcountll(left) >= need) {
        const unsigned i = (unsigned)__builtin_ctzll(left);
        left &= left-1;
        const word avoid = ((reflected >> i) | (reflected << (s->n-i))) & s->mask;
        if (visit(s, need-1, left & ~avoid, reflected | s->add[i], chosen | (1ULL<<i)))
            return 1;
    }
    return 0;
}

#ifdef _WIN32
__declspec(dllexport)
#endif
int misses(unsigned n, unsigned m, unsigned t, word *result, word *calls) {
    if (n<1 || n>63 || t>=n || m>n+1 || !result || !calls) return -1;
    search_t s = {0};
    s.n=n;
    s.mask=(1ULL<<n)-1;
    for (unsigned i=0;i<n;++i) s.add[i]=1ULL<<((t+n-i)%n);
    int ok=visit(&s,m,s.mask,0,0);
    *result=s.answer;
    *calls=s.visits;
    return ok;
}
