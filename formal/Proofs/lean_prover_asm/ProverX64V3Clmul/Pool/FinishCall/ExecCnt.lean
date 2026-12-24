module

public import ProverX64V3Clmul.Pool.FinishCall.ExecJoin
public meta import ProverX64V3Clmul.Pool.FinishCall.ExecJoin
import ProverAsm.Heavy

/-!
# The count pass's publication and join in `segments::run`, run by the symbolic executor (x86-64)

The count pass's job is published with the fixups' code shape (`ExecPub`, `ExecJoin`) at its own
directives: the lock from `POOL`'s test (`3965`, the task count the frame's word at `80`, the lock's
address at `128`), the wake loop (`L683`, `4220`), `drain`'s call (`L646`, `4003`), the join from
`drain`'s return (`4007`) to `L731` (`4567`, where `run` goes on). `cntLock`, `cntWake`,
`cntDrain` and `cntJoin` are its instances of `LockCode`, `WakeCode`, `DrainCode` and `JoinCode`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Runtime (wroteAt untouched)

@[expose] public section

/-- The count pass's job's vtable. -/
def cntVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.22"

/-- The jumps of the count pass's dispatch, from `jumpTable code`. -/
def cjt : List (Nat × Nat) :=
  [(3852, 3924), (3861, 4967), (3863, 3877), (3876, 4249), (3883, 3899), (3898, 3892), (3902, 3920),
    (3919, 3907), (3923, 3927), (3949, 5191), (3954, 4452), (3960, 4070), (3964, 4070), (3967, 4491),
    (3975, 4495), (3979, 4503), (3984, 5142), (3998, 5119), (4002, 4220), (4013, 4008), (4018, 4024),
    (4023, 4019), (4029, 4532), (4033, 4539), (4038, 5159), (4044, 4049), (4048, 4769), (4053, 4546),
    (4055, 4061), (4060, 4775), (4066, 4556), (4068, 4565), (4069, 5169), (4072, 4565), (4075, 4080),
    (4079, 4565), (4084, 5127), (4090, 4095), (4094, 4099), (4103, 4076), (4111, 4076), (4116, 4076),
    (4124, 4131), (4125, 4186), (4130, 4186), (4140, 4154), (4152, 4143), (4153, 4156), (4158, 4184),
    (4183, 4160), (4189, 4126), (4190, 4076), (4224, 4229), (4228, 4003), (4232, 4225), (4235, 4225),
    (4240, 4225), (4248, 4225), (4251, 4254), (4253, 4307), (4302, 4265), (4304, 3920), (4306, 3879),
    (4328, 4316), (4330, 3920), (4331, 3879), (4334, 4339)]

/-- The publication's cuts: `POOL`'s test (`3965`), `drain`'s call (`L646`, `4003`), the wake loop
(`L683`, `4220`), a worker's head (`L685`, `4229`), a parked started worker (`4236`), after the
futex wake (`4248`), and the slow paths' stop entries (`L721` to `L724`, `L836`). -/
def cntPubCuts : List Nat := [3965, 4003, 4220, 4229, 4236, 4248, 4491, 4495, 4503, 5142, 5119]

/-- The join's cuts: the `CLOSED` loop (`L648`, `4008`), the spin (`L650`, `4019`), `L731`
(`4567`), and the slow paths (`L726` to `L728`, `L730`, `L772`, `L774`, `L661`). -/
def cntJoinCuts : List Nat := [4008, 4019, 4567, 4532, 4539, 5159, 4769, 4775, 4556, 5169]

end

set_option Elab.async false

sym_walk cL := run code cjt cntPubCuts 3965 lockS
sym_walk cE := run code cjt cntPubCuts 4003 frS
sym_walk c0 := run code cjt cntPubCuts 4220 wake0S
sym_walk cH := run code cjt cntPubCuts 4229 wakeS
sym_walk cP := run code cjt cntPubCuts 4236 parkS
sym_walk cO := run code cjt cntPubCuts 4248 (init [])
sym_walk cjA := run code cjt cntJoinCuts 4007 (joinS 128)
sym_walk cjB := run code cjt cntJoinCuts 4008 (joinS1 128)

@[expose] public section

/-- The count pass's lock: the task count the frame's word at `80`, the lock's address at `128`. -/
def cntLock : LockCode where
  jt := cjt
  cuts := cntPubCuts
  start := 3965
  wake := 4220
  drain := 4003
  sPool := 4491
  sGpc := 4503
  sPoison := 5142
  sW0 := 5119
  sLock := 4495
  lo := 128
  vt := cntVt
  nS := .load 0 88 8
  s0 := cL.S0
  s1 := cL.S1
  s2 := cL.S2
  s3 := cL.S3
  s4 := cL.S4
  s5 := cL.S5
  eq := by rw [cL]; rfl
  regs := by heavy_decide
  writes := by heavy_decide
  lo_lt := by decide
  win := by heavy_decide
  pool := by heavy_decide
  wrote := by heavy_decide
  workers := by heavy_decide

/-- The count pass's call of `drain`. -/
def cntDrain : DrainCode where
  jt := cjt
  cuts := cntPubCuts
  site := 4003
  ret := 4007
  s0 := cE.S0
  eq := by rw [cE]; rfl
  s0_S := by heavy_decide
  writes := by heavy_decide

/-- The count pass's wake loop. -/
def cntWake : WakeCode where
  jt := cjt
  cuts := cntPubCuts
  setup := 4220
  head := 4229
  park := 4236
  back := 4248
  done := 4003
  w0 := c0.S0
  w0_eq := by rw [c0]
  w0_S := by heavy_decide
  h0 := cH.S0
  h1 := cH.S1
  h2 := cH.S2
  wH_eq := by rw [cH]; rfl
  wH_S := by heavy_decide
  p0 := cP.S0
  p1 := cP.S1
  wP_eq := by rw [cP]; rfl
  wP_S := by heavy_decide
  wP_W := by heavy_decide
  o0 := cO.S0
  wO_eq := by rw [cO]; rfl
  wO_S := by heavy_decide

/-- The count pass's join: the lock's address at `128`, to `L731`. -/
def cntJoin : JoinCode where
  jt := cjt
  cuts := cntJoinCuts
  lo := 128
  lo_lt := by decide
  ret := 4007
  loop := 4008
  spin := 4019
  fin := 4567
  sGpc := 4539
  sPoison := 5159
  sGpc2 := 4769
  sGpc3 := 4775
  sWake := 4556
  sPay := 5169
  sLock := 4532
  a0 := cjA.S0
  jA_eq := by rw [cjA]
  jA_S := by heavy_decide
  b0 := cjB.S0
  b1 := cjB.S1
  b2 := cjB.S2
  b3 := cjB.S3
  b4 := cjB.S4
  b5 := cjB.S5
  b6 := cjB.S6
  b7 := cjB.S7
  b8 := cjB.S8
  jB_eq := by rw [cjB]; rfl
  b5_S := by heavy_decide
  win := by heavy_decide
  zero := by heavy_decide

end

end ProverX64V3Clmul.Pool.FinishCall
