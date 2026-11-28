# KCSS 옵션: -O -e -Q -w -v -g -d -s -P, 표준 입력
K=$1
$K hello.kr -l System -O0 -eUTF-8 -wall -vnote -g -o a && ./a
$K hello.kr -l System -Of2sc -Qsize=1MiB -Qtime=10s -d -s -o b && ./b
$K hello.kr -l System -Qsize=1kB -o c 2>/dev/null || echo size-bound-held
[ -f c ] || echo no-artefact
$K hello.kr -Off 2>&1 | cut -d' ' -f1
$K hello.kr -Ocd 2>&1 | cut -d' ' -f1
$K hello.kr -elatin1 2>&1 | cut -d' ' -f1
$K hello.kr -ffeature 2>&1 | cut -d' ' -f1
$K hello.kr -wbogus 2>&1 | cut -d' ' -f1
$K pfx.kr -l System -P mylib=lib -o p && ./p
$K - -l System -o i < hello.kr && ./i
