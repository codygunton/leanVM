/* The small program on which `test.py` tries the recorder: an entry with one import that is there, a weak one that is not, two statics, a relocated word
   and a thread-local. With the argument `dirty` it writes a static before the call, and with `thread` it has a second thread. */
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

long counter;
const char *message = "small";
long table[4] = {3, 5, 7, 11};
_Thread_local long cell = 64;
extern void absent(void) __attribute__((weak));

static const char *const names[] = {"one", "two"};

__attribute__((noinline)) long entry(const long *input, long *output) {
  char *p = malloc(8);
  if (!p) return 1;
  if (absent) absent();
  memcpy(p, input, 8);
  counter += table[1];
  cell += counter;
  memcpy(output, p, 8);
  free(p);
  return names[*input & 1][0] == 'o' ? 2 : 0;
}

static void *wait_for_ever(void *p) { for (;;) pause(); return p; }

int main(int argc, char **argv) {
  long input = 41, output = 0;
  pthread_t t;
  if (argc > 1 && !strcmp(argv[1], "dirty")) counter = 9;
  if (argc > 1 && !strcmp(argv[1], "thread") && pthread_create(&t, 0, wait_for_ever, 0)) return 3;
  long r = entry(&input, &output);
  return r == 0 && output == 41 && message[0] == 's' ? 0 : 1;
}
