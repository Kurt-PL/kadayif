# 정적 라이브러리 name.sl (kc -c 오브젝트의 ar 묶음)과 instruction output 피연산자 file.s (KCSS §5, §4.9)
K=$1
$K -c geo.kr || exit 1
ar rcs geo.sl geo.o
cp geo.o.kr geo.sl.kr
$K main.kr -L . -l geo -l System -o p1 && ./p1
$K main.kr geo.sl -l System -o p2 && ./p2
$K -S main.kr -l System -o main.s && $K main.s geo.o -l System -o p3 && ./p3
