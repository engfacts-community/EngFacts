! EngFacts certificates from modern Fortran (2018): exact rationals, Lean check.
!
!   make && ./warren_truss [PANELS]
!
! Three kinds of certificate, as in the C++, Java and Rust examples:
!   * truss-equilibrium: exact solution of the nodal equilibrium equations;
!   * truss-stability:   exact inverse of the statics matrix [A | E];
!   * dlti-lyapunov:     stability of a sampled double integrator with feedback.
! This program is untrusted: the Lean checker decides. A tampered certificate
! must be rejected. A verified certificate concerns the stated model, not the
! safety of a real structure (DISCLAIMER.md).

module rationals
  use, intrinsic :: iso_fortran_env, only: int64
  implicit none
  integer, parameter :: i16 = selected_int_kind(38)  ! 128-bit intermediates
  type :: rat                                        ! den > 0, lowest terms
    integer(int64) :: num = 0, den = 1
  end type
  interface operator(+)
    module procedure add
  end interface
  interface operator(-)
    module procedure subtract, negate
  end interface
  interface operator(*)
    module procedure multiply
  end interface
  interface operator(/)
    module procedure divide
  end interface
  private :: add, subtract, negate, multiply, divide, wide
contains
  function make(n0, d0) result(r)
    integer(i16), intent(in) :: n0, d0
    type(rat) :: r
    integer(i16) :: n, d, a, b, t, big
    n = n0; d = d0
    if (d == 0) error stop 'zero denominator'
    if (d < 0) then
      n = -n; d = -d
    end if
    a = abs(n); b = d
    do while (b /= 0)
      t = mod(a, b); a = b; b = t
    end do
    n = n / a; d = d / a
    big = huge(0_int64)
    if (abs(n) > big .or. d > big) error stop 'rational overflow: use big integers'
    r%num = int(n, int64); r%den = int(d, int64)
  end function
  ! Build a rational from default integers.
  function q_(n, d) result(r)
    integer, intent(in) :: n
    integer, intent(in), optional :: d
    type(rat) :: r
    if (present(d)) then
      r = make(int(n, i16), int(d, i16))
    else
      r = make(int(n, i16), 1_i16)
    end if
  end function
  elemental function wide(k) result(w)
    integer(int64), intent(in) :: k
    integer(i16) :: w
    w = int(k, i16)
  end function
  function add(a, b) result(r)
    type(rat), intent(in) :: a, b
    type(rat) :: r
    integer(i16) :: x, y
    x = wide(a%num) * wide(b%den); y = wide(b%num) * wide(a%den)
    r = make(x + y, wide(a%den) * wide(b%den))
  end function
  function negate(a) result(r)
    type(rat), intent(in) :: a
    type(rat) :: r
    r%num = -a%num; r%den = a%den
  end function
  function subtract(a, b) result(r)
    type(rat), intent(in) :: a, b
    type(rat) :: r
    r = a + negate(b)
  end function
  function multiply(a, b) result(r)
    type(rat), intent(in) :: a, b
    type(rat) :: r
    r = make(wide(a%num) * wide(b%num), wide(a%den) * wide(b%den))
  end function
  function divide(a, b) result(r)
    type(rat), intent(in) :: a, b
    type(rat) :: r
    if (b%num == 0) error stop 'division by zero'
    r = make(wide(a%num) * wide(b%den), wide(a%den) * wide(b%num))
  end function

  ! Solve M X = R exactly (Gauss-Jordan); stops if M is singular.
  function solve(M, R) result(X)
    type(rat), intent(in) :: M(:, :), R(:, :)
    type(rat), allocatable :: X(:, :), W(:, :), row(:)
    type(rat) :: f
    integer :: n, c, p, i, j, cols
    n = size(M, 1); cols = n + size(R, 2)
    allocate (W(n, cols), row(cols), X(n, size(R, 2)))
    W(:, :n) = M; W(:, n+1:) = R
    do c = 1, n
      p = c
      do while (W(p, c)%num == 0)
        p = p + 1
        if (p > n) error stop 'singular matrix'
      end do
      row = W(p, :); W(p, :) = W(c, :); W(c, :) = row
      f = W(c, c)
      do j = 1, cols
        W(c, j) = W(c, j) / f
      end do
      do i = 1, n
        if (i == c .or. W(i, c)%num == 0) cycle
        f = W(i, c)
        do j = c, cols
          W(i, j) = W(i, j) - f * W(c, j)
        end do
      end do
    end do
    X = W(:, n+1:)
  end function

  function identity(n) result(E)
    integer, intent(in) :: n
    type(rat) :: E(n, n)
    integer :: i
    do i = 1, n
      E(i, i) = q_(1)
    end do
  end function

  function matmul_rat(X, Y) result(Z)
    type(rat), intent(in) :: X(:, :), Y(:, :)
    type(rat) :: Z(size(X, 1), size(Y, 2))
    integer :: i, j, k
    do i = 1, size(X, 1)
      do j = 1, size(Y, 2)
        do k = 1, size(Y, 1)
          Z(i, j) = Z(i, j) + X(i, k) * Y(k, j)
        end do
      end do
    end do
  end function

  function transposed(X) result(T)
    type(rat), intent(in) :: X(:, :)
    type(rat) :: T(size(X, 2), size(X, 1))
    integer :: i, j
    do i = 1, size(X, 1)
      do j = 1, size(X, 2)
        T(j, i) = X(i, j)
      end do
    end do
  end function

  ! Exact M = L diag(D) L^T; stops unless M is positive definite.
  subroutine ldl(M, L, D)
    type(rat), intent(in) :: M(:, :)
    type(rat), intent(out) :: L(:, :), D(:)
    type(rat) :: x
    integer :: i, j, k
    L = identity(size(M, 1))
    do j = 1, size(M, 1)
      x = M(j, j)
      do k = 1, j - 1
        x = x - L(j, k) * L(j, k) * D(k)
      end do
      if (x%num <= 0) error stop 'matrix is not positive definite'
      D(j) = x
      do i = j + 1, size(M, 1)
        x = M(i, j)
        do k = 1, j - 1
          x = x - L(i, k) * L(j, k) * D(k)
        end do
        L(i, j) = x / D(j)
      end do
    end do
  end subroutine
end module

module certificates
  use rationals
  implicit none
  type :: truss
    integer :: dim = 2
    type(rat), allocatable :: coords(:, :), loads(:, :)  ! node, direction
    integer, allocatable :: elements(:, :)               ! (2, m), nodes from 1
    integer, allocatable :: support_node(:)              ! nodes from 1
    logical, allocatable :: restrained(:, :)             ! (dim, support)
  end type
contains
  function int_json(k) result(s)
    integer(int64), intent(in) :: k
    character(:), allocatable :: s
    character(32) :: buf
    write (buf, '(i0)') k
    s = trim(buf)
  end function
  function rat_json(r) result(s)
    type(rat), intent(in) :: r
    character(:), allocatable :: s
    s = '{"num":' // int_json(r%num) // ',"den":' // int_json(r%den) // '}'
  end function
  function vector_json(v) result(s)
    type(rat), intent(in) :: v(:)
    character(:), allocatable :: s
    integer :: i
    s = '['
    do i = 1, size(v)
      if (i > 1) s = s // ','
      s = s // rat_json(v(i))
    end do
    s = s // ']'
  end function
  function matrix_json(M) result(s)
    type(rat), intent(in) :: M(:, :)
    character(:), allocatable :: s
    integer :: i
    s = '['
    do i = 1, size(M, 1)
      if (i > 1) s = s // ','
      s = s // vector_json(M(i, :))
    end do
    s = s // ']'
  end function

  function warren(panels, load) result(t)
    integer, intent(in) :: panels, load
    type(truss) :: t
    integer :: i, n, e
    n = 2 * panels + 1
    allocate (t%coords(n, 2), t%loads(n, 2), t%elements(2, 4 * panels - 1))
    do i = 0, panels
      t%coords(i + 1, 1) = q_(2 * i)
    end do
    e = 0
    do i = 1, panels
      t%coords(panels + 1 + i, 1) = q_(2 * i - 1)
      t%coords(panels + 1 + i, 2) = q_(1)
      t%loads(panels + 1 + i, 2) = q_(load)
      call member(i, i + 1)
    end do
    do i = 1, panels - 1
      call member(panels + 1 + i, panels + 2 + i)
    end do
    do i = 1, panels
      call member(i, panels + 1 + i)
      call member(panels + 1 + i, i + 1)
    end do
    t%support_node = [1, panels + 1]
    t%restrained = reshape([.true., .true., .false., .true.], [2, 2])
  contains
    subroutine member(u, v)
      integer, intent(in) :: u, v
      e = e + 1
      t%elements(:, e) = [u, v]
    end subroutine
  end function

  ! Square statics matrix [A | E]; rows (node, direction), columns elements
  ! then restrained directions (supports are listed by increasing node).
  function statics(t) result(S)
    type(truss), intent(in) :: t
    type(rat), allocatable :: S(:, :)
    type(rat) :: delta
    integer :: d, m, e, k, j, col, u, v
    d = t%dim; m = size(t%elements, 2)
    if (m + count(t%restrained) /= d * size(t%coords, 1)) &
      error stop 'this producer handles determinate trusses (m + r = d n)'
    allocate (S(d * size(t%coords, 1), m + count(t%restrained)))
    do e = 1, m
      u = t%elements(1, e); v = t%elements(2, e)
      do k = 1, d
        delta = t%coords(v, k) - t%coords(u, k)
        S((u - 1) * d + k, e) = delta
        S((v - 1) * d + k, e) = -delta
      end do
    end do
    col = m
    do j = 1, size(t%support_node)
      do k = 1, d
        if (.not. t%restrained(k, j)) cycle
        col = col + 1
        S((t%support_node(j) - 1) * d + k, col) = q_(1)
      end do
    end do
  end function

  ! Force densities q and reactions r for the loads of t.
  subroutine equilibrium(t, q, r)
    type(truss), intent(in) :: t
    type(rat), allocatable, intent(out) :: q(:), r(:, :)
    type(rat), allocatable :: rhs(:, :), x(:, :)
    integer :: i, k, j, d, m, col
    d = t%dim; m = size(t%elements, 2)
    allocate (rhs(d * size(t%coords, 1), 1), r(size(t%coords, 1), d))
    do i = 1, size(t%coords, 1)
      do k = 1, d
        rhs((i - 1) * d + k, 1) = -t%loads(i, k)
      end do
    end do
    x = solve(statics(t), rhs)
    q = x(:m, 1)
    col = m
    do j = 1, size(t%support_node)
      do k = 1, d
        if (.not. t%restrained(k, j)) cycle
        col = col + 1
        r(t%support_node(j), k) = x(col, 1)
      end do
    end do
  end subroutine

  ! Fields shared by the truss certificates; q is added when present.
  function geometry_json(t, q) result(s)
    type(truss), intent(in) :: t
    type(rat), intent(in), optional :: q(:)
    character(:), allocatable :: s
    integer :: e, j, k
    s = '"dim":' // int_json(int(t%dim, int64)) // ',"coords":' // matrix_json(t%coords) // &
        ',"elements":['
    do e = 1, size(t%elements, 2)          ! JSON indices start at 0
      if (e > 1) s = s // ','
      s = s // '{"u":' // int_json(int(t%elements(1, e) - 1, int64)) // &
          ',"v":' // int_json(int(t%elements(2, e) - 1, int64))
      if (present(q)) s = s // ',"q":' // rat_json(q(e))
      s = s // '}'
    end do
    s = s // '],"supports":['
    do j = 1, size(t%support_node)
      if (j > 1) s = s // ','
      s = s // '{"node":' // int_json(int(t%support_node(j) - 1, int64)) // ',"restrained":['
      do k = 1, t%dim
        if (k > 1) s = s // ','
        if (t%restrained(k, j)) then
          s = s // 'true'
        else
          s = s // 'false'
        end if
      end do
      s = s // ']}'
    end do
    s = s // ']'
  end function

  function equilibrium_json(t, q, r) result(s)
    type(truss), intent(in) :: t
    type(rat), intent(in) :: q(:), r(:, :)
    character(:), allocatable :: s
    s = '{"kind":"truss-equilibrium",' // geometry_json(t, q) // ',"loads":' // &
        matrix_json(t%loads) // ',"reactions":' // matrix_json(r) // '}'
  end function

  function stability_json(t) result(s)
    type(truss), intent(in) :: t
    character(:), allocatable :: s
    type(rat), allocatable :: M(:, :)
    M = statics(t)
    s = '{"kind":"truss-stability",' // geometry_json(t) // ',"rightInverse":' // &
        matrix_json(solve(M, identity(size(M, 1)))) // '}'
  end function

  ! x[k+1] = A x[k]: P solves A^T P A - P = -I. The choices eps = 1/2 and
  ! rho = 1 - 1/(2 trace P) always work for a stable A; the checker proves it.
  function lyapunov_json(A) result(s)
    type(rat), intent(in) :: A(:, :)
    character(:), allocatable :: s
    type(rat), allocatable :: K(:, :), rhs(:, :), x(:, :)
    type(rat), dimension(size(A, 1), size(A, 1)) :: P, M1, M2, L1, L2
    type(rat) :: D1(size(A, 1)), D2(size(A, 1)), eps, rho, tr
    integer :: n, i, j, u, v, row
    n = size(A, 1)
    allocate (K(n * n, n * n), rhs(n * n, 1))
    do i = 1, n
      do j = 1, n
        row = (i - 1) * n + j
        do u = 1, n
          do v = 1, n
            K(row, (u - 1) * n + v) = A(u, i) * A(v, j)
          end do
        end do
        K(row, row) = K(row, row) - q_(1)
        if (i == j) rhs(row, 1) = q_(-1)
      end do
    end do
    x = solve(K, rhs)
    do i = 1, n
      do j = 1, n
        P(i, j) = x((i - 1) * n + j, 1)
      end do
      tr = tr + P(i, i)
    end do
    eps = q_(1, 2)
    rho = q_(1) - q_(1) / (q_(2) * tr)
    M1 = P
    M2 = matmul_rat(matmul_rat(transposed(A), P), A)
    do i = 1, n
      do j = 1, n
        M2(i, j) = rho * P(i, j) - M2(i, j)
      end do
      M1(i, i) = P(i, i) - eps
    end do
    call ldl(M1, L1, D1)
    call ldl(M2, L2, D2)
    s = '{"kind":"dlti-lyapunov","A":' // matrix_json(A) // ',"P":' // matrix_json(P) // &
        ',"epsilon":' // rat_json(eps) // ',"rho":' // rat_json(rho) // &
        ',"L1":' // matrix_json(L1) // ',"D1":' // vector_json(D1) // &
        ',"L2":' // matrix_json(L2) // ',"D2":' // vector_json(D2) // '}'
  end function

  ! Closed loop A - B K of a double integrator with sampling period h.
  function closed_loop(h, k1, k2) result(A)
    type(rat), intent(in) :: h, k1, k2
    type(rat) :: A(2, 2), b1, b2
    b1 = h * h / q_(2); b2 = h
    A(1, 1) = q_(1) - b1 * k1; A(1, 2) = h - b1 * k2
    A(2, 1) = -(b2 * k1);      A(2, 2) = q_(1) - b2 * k2
  end function

  subroutine save_text(name, text)
    character(*), intent(in) :: name, text
    integer :: unit
    open (newunit=unit, file=name, access='stream', form='unformatted', &
          status='replace', action='write')
    write (unit) text
    close (unit)
  end subroutine
end module

program main
  use certificates
  implicit none
  type(truss) :: t
  type(rat), allocatable :: q(:), r(:, :)
  character(4096) :: home
  character(32) :: arg
  character(:), allocatable :: checker
  integer :: panels, status, good, bad
  panels = 4
  if (command_argument_count() > 0) then
    call get_command_argument(1, arg)
    read (arg, *) panels
  end if
  call get_environment_variable('ENGFACTS_HOME', home, status=status)
  if (status /= 0) home = '../..'
  checker = '"' // trim(home) // '/scripts/engfacts-check" '
  t = warren(panels, load=-10)
  call equilibrium(t, q, r)
  call save_text('warren_fortran.json', equilibrium_json(t, q, r))
  q(1) = q(1) + q_(1)  ! tamper with one force density
  call save_text('warren_fortran_tampered.json', equilibrium_json(t, q, r))
  call save_text('warren_fortran_stability.json', stability_json(t))
  call save_text('lyapunov_fortran.json', lyapunov_json(closed_loop(q_(1), q_(1, 4), q_(7, 8))))
  call execute_command_line(checker // 'warren_fortran.json warren_fortran_stability.json ' // &
                            'lyapunov_fortran.json', exitstat=good)
  call execute_command_line(checker // 'warren_fortran_tampered.json', exitstat=bad)
  if (good /= 0 .or. bad /= 1) error stop 'UNEXPECTED checker result'
  print '(a)', 'as expected: equilibrium, stability and Lyapunov certificates verified, ' // &
    'tampered rejected'
end program
