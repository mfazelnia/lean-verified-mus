; Two independent conflicts: {low, high} and {high, sum, small}
(declare-const x Int)
(declare-const y Int)
(assert (! (< x 3) :named low))
(assert (! (> x 5) :named high))
(assert (! (= (+ x y) 6) :named sum))
(assert (! (> y 1) :named small))
