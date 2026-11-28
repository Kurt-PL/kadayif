# 분리 번역 (KCSS §4.1 -c, §5, §6.2): 오브젝트와 인터페이스 원천
K=$1
$K -c geo.kr || exit 1
$K main.kr geo.o -l System -o p1 && ./p1
$K -c main.kr && $K main.o geo.o -l System -o p2 && ./p2
rm -f geo.o geo.o.kr
$K main.kr geo.kr -l System -o p3 && ./p3
$K geo.o.kr && echo interface-ok
