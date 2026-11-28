# 동적 라이브러리 (KCSS §4.3 -G, §4.9, §6.2): file.dl과 file.dl.kr
K=$1
$K -G geo.kr -o geo.dl || exit 1
$K main.kr -L . -l geo -l System -o p1 && ./p1
$K main.kr geo.dl -l System -o p2 && ./p2
$K -G -s geo.kr -o geo2.dl 2>&1 | grep -c foolish
