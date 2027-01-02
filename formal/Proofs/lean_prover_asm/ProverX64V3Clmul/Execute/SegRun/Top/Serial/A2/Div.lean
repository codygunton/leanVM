module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks
public import ProverAsm.Commit.X64.Absorb.Div

/-!
# `segments::run`'s part a2 (x86-64): the bounds' divisions

The bounds' `Vec<usize>` (`(0..=segs).map(|c| (n - 6) * c / segs + 5)`) divides by the segment
count `segs` (ghost 201, in R8): two divisions a turn of the loop (`bl`, 1621), one or two for the
last bounds (`bz`, 1657). Each is `divl` when both operands fit 32 bits, else `div`. The walks stop
at each division (`Serial.A2.Walks`); here the template's ghosts 283 to 286 are set to the
quotients and remainders (`At2.update`, `blG`, `bzG`), the machine steps over the division
(`step_div`, `divStep`) and the walk goes on from the state it leaves (`afterDiv`), to the walks'
ends (`blTail`, `bzTail`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)
open ProverAsm.Commit.X64.Absorb (shr_or_eq_zero)

@[expose] public section

/-! ## The ghosts -/

/-- `g` with ghosts 283 to 286 the quotients and remainders of `x1` and `x2` by `segs`
(ghost 201). -/
def divG (g : Nat → BitVec 64) (x1 x2 : Nat) : Nat → BitVec 64 :=
  let s := (g 201).toNat
  setG (setG (setG (setG g 283 (BitVec.ofNat 64 (x1 / s))) 284 (BitVec.ofNat 64 (x1 % s))) 285
    (BitVec.ofNat 64 (x2 / s))) 286 (BitVec.ofNat 64 (x2 % s))

/-- The bounds' loop's dividends: `c (n - 6)` and `n - 6 + c (n - 6)` (ghosts 281, 203). -/
def blG (g : Nat → BitVec 64) : Nat → BitVec 64 :=
  divG g (g 281).toNat (BinOp.apply .add .W64 (g 203) (g 281)).toNat

/-- The last bounds' dividends: `c (n - 6)` for the index `c` (ghost 282) and `segs (n - 6)`. -/
def bzG (g : Nat → BitVec 64) : Nat → BitVec 64 :=
  divG g (BinOp.apply .mul .W64 (g 282) (g 203)).toNat (BinOp.apply .mul .W64 (g 203) (g 201)).toNat

/-- The walks' ends past the bounds' loop's divisions: at `bz` (1657) or `bl` (1621). -/
def blTail : List Leaf :=
  (run code jt stopsD 1614 (afterDiv 285 286 wBl32.S0)).getD [] ++
    (run code jt stopsD 1644 (afterDiv 285 286 wBl32.S0)).getD [] ++
    (run code jt stopsD 1614 (afterDiv 285 286 wBl64.S0)).getD [] ++
    (run code jt stopsD 1644 (afterDiv 285 286 wBl64.S0)).getD []

/-- The walks' ends past the last bounds' divisions for an odd count: at `bw` (1707). -/
def bzTail : List Leaf :=
  (run code jt stopsD 1703 (afterDiv 285 286 wBz32.S0)).getD [] ++
    (run code jt stopsD 1697 (afterDiv 285 286 wBz32.S1)).getD [] ++
    (run code jt stopsD 1703 (afterDiv 285 286 wBz64.S0)).getD [] ++
    (run code jt stopsD 1697 (afterDiv 285 286 wBz64.S1)).getD []

/-- The same for an even count. -/
def beTail : List Leaf :=
  (run code jt stopsD 1703 (afterDiv 285 286 wBe.S1)).getD [] ++
    (run code jt stopsD 1697 (afterDiv 285 286 wBe.S2)).getD []

end

/-! ## The code and the templates -/

public section

theorem code1628 : SegmentsRun.code[1628]? = some (divDir .W64 .r8) := by decide +kernel
theorem code1633 : SegmentsRun.code[1633]? = some (divDir .W32 .r8) := by decide +kernel
theorem code1613 : SegmentsRun.code[1613]? = some (divDir .W64 .r8) := by decide +kernel
theorem code1643 : SegmentsRun.code[1643]? = some (divDir .W32 .r8) := by decide +kernel
theorem code1673 : SegmentsRun.code[1673]? = some (divDir .W64 .r8) := by decide +kernel
theorem code1680 : SegmentsRun.code[1680]? = some (divDir .W32 .r8) := by decide +kernel
theorem code1696 : SegmentsRun.code[1696]? = some (divDir .W64 .r8) := by decide +kernel
theorem code1702 : SegmentsRun.code[1702]? = some (divDir .W32 .r8) := by decide +kernel

/-- `bl`, `bz` and `bzE` mention none of the ghosts 283 to 286. -/
theorem bl_free : ∀ j ∈ [283, 284, 285, 286], stFree (some j) bl.S = true ∧ ∀ p ∈ bl.rs, p.1 ≠ j := by
  decide +kernel

theorem bz_free : ∀ j ∈ [283, 284, 285, 286], stFree (some j) bz.S = true ∧ ∀ p ∈ bz.rs, p.1 ≠ j := by
  decide +kernel

theorem bzE_free : ∀ j ∈ [283, 284, 285, 286], stFree (some j) bzE.S = true ∧ ∀ p ∈ bzE.rs, p.1 ≠ j := by
  decide +kernel

end

/-! ## A division -/

section
variable [Host] {k : Nat}

omit [Host] in
/-- The low 32 bits' value. -/
theorem low32_toNat (y : BitVec 64) : (low .W32 y).toNat = y.toNat % 2 ^ 32 := by
  simp [low, Width.bits]

omit [Host] in
/-- The low 32 bits of the low 32 bits. -/
theorem low32_trunc_toNat (y : BitVec 64) :
    (low .W32 (UnOp.apply .trunc .W32 y)).toNat = y.toNat % 2 ^ 32 := by
  simp [UnOp.apply, low, ext, Width.bits]

omit [Host] in
theorem low64_toNat (y : BitVec 64) : (low .W64 y).toNat = y.toNat := by
  rw [low_W64]

omit [Host] in
/-- The test of the 32-bit path, on two values. -/
theorem cond32 (y s : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 y s) (BitVec.ofNat 64 32))
      (BitVec.ofNat 64 0) = decide (y.toNat < 2 ^ 32 ∧ s.toNat < 2 ^ 32) := by
  have e : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x => by simp
  have := shr_or_eq_zero y.isLt s.isLt
  rwa [e, e] at this

/-- **`div r8` or `divl r8d`** at directive `d`, the leaf `S` with RAX `ea`, RDX `0`, R8 ghost 201:
the low bits of the dividend `x`, of the divisor `s > 0`; the ghosts `i` and `j` the quotient and the
remainder. The machine goes on at `d + 1` from `afterDiv i j S`. -/
theorem divStep {env : Env} {S : SState} {st' : MachineState} {w : Width} (hw : w = .W32 ∨ w = .W64)
    {d : Nat} (hp : PlacedBut 2006 code k) (hc : SegmentsRun.code[d]? = some (divDir w .r8))
    (hpc : st'.pc = Host.addrOf (k + d)) (hm : Match env S st'.data) {ea : Sym}
    (hrax : S.reg .rax = some ea) (hrdx : S.reg .rdx = some (.lit 0))
    (hr8 : S.reg .r8 = some (.var 201)) {x s : Nat} (hx : (low w (ea.eval env)).toNat = x)
    (hsv : (low w (env.vars 201)).toNat = s) (hs : 0 < s) {i j : Nat}
    (hi : env.vars i = BitVec.ofNat 64 (x / s)) (hj : env.vars j = BitVec.ofNat 64 (x % s))
    {R : MachineState → Prop}
    (cont : ∀ s', s'.pc = Host.addrOf (k + (d + 1)) → Match env (afterDiv i j S) s'.data →
      Eventually (step1 Host.exe) R s') (hd : d ≠ 2006 := by decide) :
    Eventually (step1 Host.exe) R st' := by
  obtain ⟨dd, pc⟩ := st'
  simp only at hpc
  subst hpc
  have e8 : dd.regs.get64 .r8 = env.vars 201 := hm.regs .r8 _ hr8
  have eax : dd.regs.get64 .rax = ea.eval env := hm.regs .rax _ hrax
  have edx : dd.regs.get64 .rdx = BitVec.ofNat 64 0 := hm.regs .rdx _ hrdx
  refine Eventually.bind (step_div hw (hp.infix hd hc) hm ?_ ?_ ?_ ?_) fun s' ⟨h1, h2⟩ =>
    cont s' (by rw [h1, Nat.add_assoc]) h2
  · rw [edx]; rcases hw with rfl | rfl <;> rfl
  · rw [e8]
    intro h
    have := congrArg BitVec.toNat h
    rw [hsv] at this
    rcases hw with rfl | rfl <;> simp at this <;> omega
  · rw [hi, udivW, eax, e8, hx, hsv]
  · rw [hj, umodW, eax, e8, hx, hsv]

end

/-! ## The ghosts' values -/

section

theorem divG_low (g : Nat → BitVec 64) (x1 x2 : Nat) {j : Nat} (hj : j < 283 ∨ 286 < j) :
    divG g x1 x2 j = g j := by
  unfold divG
  rw [setG_ne (by omega), setG_ne (by omega), setG_ne (by omega), setG_ne (by omega)]

theorem divG_283 (g : Nat → BitVec 64) (x1 x2 : Nat) :
    divG g x1 x2 283 = BitVec.ofNat 64 (x1 / (g 201).toNat) := by
  simp [divG, setG]

theorem divG_284 (g : Nat → BitVec 64) (x1 x2 : Nat) :
    divG g x1 x2 284 = BitVec.ofNat 64 (x1 % (g 201).toNat) := by
  simp [divG, setG]

theorem divG_285 (g : Nat → BitVec 64) (x1 x2 : Nat) :
    divG g x1 x2 285 = BitVec.ofNat 64 (x2 / (g 201).toNat) := by
  simp [divG, setG]

theorem divG_286 (g : Nat → BitVec 64) (x1 x2 : Nat) :
    divG g x1 x2 286 = BitVec.ofNat 64 (x2 % (g 201).toNat) := by
  simp [divG, setG]

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}

/-- **The ghosts set at a template that mentions none of them** (`bl`, `bz`): its facts and heap part
do not read them. -/
theorem At2.divG {C : Cut2} (hA : At2 k m0 fsz Out H C P g st rel)
    (hfree : ∀ j ∈ [283, 284, 285, 286], stFree (some j) C.S = true ∧ ∀ p ∈ C.rs, p.1 ≠ j)
    (hH : ∀ g' j x a, 283 ≤ j → j ≤ 286 → (H (setG g' j x) a ↔ H g' a))
    (hP : ∀ g' j x d, 283 ≤ j → j ≤ 286 → P g' d → P (setG g' j x) d) (x1 x2 : Nat) :
    At2 k m0 fsz Out H C P (divG g x1 x2) st rel := by
  have f := fun j (h : j ∈ [283, 284, 285, 286]) => hfree j h
  have a1 := At2.update hA (j := 283) (x := BitVec.ofNat 64 (x1 / (g 201).toNat)) (by decide) (f 283 (by simp)).2 (f
      283 (by simp)).1
    (fun a => hH _ _ _ a (by decide) (by decide)) (hP _ _ _ _ (by decide) (by decide) hA.p)
  have a2 := At2.update a1 (j := 284) (x := BitVec.ofNat 64 (x1 % (g 201).toNat)) (by decide) (f 284 (by simp)).2 (f
      284 (by simp)).1
    (fun a => hH _ _ _ a (by decide) (by decide)) (hP _ _ _ _ (by decide) (by decide) a1.p)
  have a3 := At2.update a2 (j := 285) (x := BitVec.ofNat 64 (x2 / (g 201).toNat)) (by decide) (f 285 (by simp)).2 (f
      285 (by simp)).1
    (fun a => hH _ _ _ a (by decide) (by decide)) (hP _ _ _ _ (by decide) (by decide) a2.p)
  exact At2.update a3 (j := 286) (x := BitVec.ofNat 64 (x2 % (g 201).toNat)) (by decide) (f 286 (by simp)).2 (f 286
      (by simp)).1
    (fun a => hH _ _ _ a (by decide) (by decide)) (hP _ _ _ _ (by decide) (by decide) a3.p)

end

/-! ## The bounds' loop's divisions -/

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}

/-- A division of `y` by `segs` along the 32-bit path (its test passed) or the 64-bit one, by the
ghosts `i`, `j` its results. -/
theorem divStepG {env : Env} {S : SState} {st' : MachineState} {w : Width} (hw : w = .W32 ∨ w = .W64)
    {d : Nat} (hp : PlacedBut 2006 code k) (hc : SegmentsRun.code[d]? = some (divDir w .r8))
    (hpc : st'.pc = Host.addrOf (k + d)) (hm : Match env S st'.data) {ea : Sym} {y : BitVec 64}
    (hrax : S.reg .rax = some ea) (hrdx : S.reg .rdx = some (.lit 0))
    (hr8 : S.reg .r8 = some (.var 201))
    (hx : (low w (ea.eval env)).toNat = y.toNat) (hsv : (low w (env.vars 201)).toNat = (env.vars 201).toNat)
    (hs : env.vars 201 ≠ 0) {i j : Nat}
    (hi : env.vars i = BitVec.ofNat 64 (y.toNat / (env.vars 201).toNat))
    (hj : env.vars j = BitVec.ofNat 64 (y.toNat % (env.vars 201).toNat))
    {R : MachineState → Prop}
    (cont : ∀ s', s'.pc = Host.addrOf (k + (d + 1)) → Match env (afterDiv i j S) s'.data →
      Eventually (step1 Host.exe) R s') (hd : d ≠ 2006 := by decide) :
    Eventually (step1 Host.exe) R st' :=
  divStep hw hp hc hpc hm hrax hrdx hr8 hx hsv
    (Nat.pos_of_ne_zero fun h => hs (BitVec.eq_of_toNat_eq (by simpa using h))) hi hj cont hd

omit [Host] in
/-- The 32-bit path's test, at the leaf: both operands below `2 ^ 32`. -/
theorem lt32_of_cond {y s : BitVec 64}
    (h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 y s) (BitVec.ofNat 64 32))
      (BitVec.ofNat 64 0) = true) : y.toNat < 2 ^ 32 ∧ s.toNat < 2 ^ 32 := by
  rw [cond32] at h
  exact of_decide_eq_true h

omit [Host] in
theorem true_of_not_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> simp_all

omit [Host] in
theorem low32_of_lt {y : BitVec 64} (h : y.toNat < 2 ^ 32) : (low .W32 y).toNat = y.toNat := by
  rw [low32_toNat, Nat.mod_eq_of_lt h]

omit [Host] in
theorem low32_trunc_of_lt {y : BitVec 64} (h : y.toNat < 2 ^ 32) :
    (low .W32 (UnOp.apply .trunc .W32 y)).toNat = y.toNat := by
  rw [low32_trunc_toNat, Nat.mod_eq_of_lt h]

omit [Host] in
/-- A leaf in one of the four walks of `blTail`. -/
theorem mem_blTail {lf : Leaf} :
    (lf ∈ (run code jt stopsD 1614 (afterDiv 285 286 wBl32.S0)).getD [] →  lf ∈ blTail) ∧
    (lf ∈ (run code jt stopsD 1644 (afterDiv 285 286 wBl32.S0)).getD [] → lf ∈ blTail) ∧
    (lf ∈ (run code jt stopsD 1614 (afterDiv 285 286 wBl64.S0)).getD [] → lf ∈ blTail) ∧
    (lf ∈ (run code jt stopsD 1644 (afterDiv 285 286 wBl64.S0)).getD [] → lf ∈ blTail) := by
  unfold blTail
  simp only [List.mem_append]
  exact ⟨fun h => .inl (.inl (.inl h)), fun h => .inl (.inl (.inr h)), fun h => .inl (.inr h),
    fun h => .inr h⟩

/-- **The bounds' loop's divisions** (`bl`, 1621): with the ghosts 283 to 286 the quotients and
remainders of `c (n - 6)` and `n - 6 + c (n - 6)` by `segs` (`blG`), the machine reaches one of the
walks' ends (`blTail`), from the template at the new ghosts (`cont`). -/
theorem bl_walk (hp : PlacedBut 2006 code k) (hA : At2 k m0 fsz Out H bl P g st rel) (hs : g 201 ≠ 0)
    (hH : ∀ g' j x a, 283 ≤ j → j ≤ 286 → (H (setG g' j x) a ↔ H g' a))
    (hP : ∀ g' j x d, 283 ≤ j → j ≤ 286 → P g' d → P (setG g' j x) d) {R : MachineState → Prop}
    (cont : At2 k m0 fsz Out H bl P (blG g) st rel → ∀ lf ∈ blTail, ∀ st',
      lf.Holds (bl.envAt k (blG g) st.data) k st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hA1 : At2 k m0 fsz Out H bl P (blG g) st rel := At2.divG hA bl_free hH hP _ _
  have c := cont hA1
  generalize hE : bl.envAt k (blG g) st.data = env at c
  have e : ∀ j, j < 283 ∨ 286 < j → env.vars j = g j := fun j hj => by
    rw [← hE]; show blG g j = g j; unfold blG; exact divG_low g _ _ hj
  have e201 := e 201 (by decide)
  have hs' : env.vars 201 ≠ 0 := by rw [e201]; exact hs
  have hwf : env.WFRo := hE ▸ hA1.wf
  have hm0 : Match env bl.S st.data := hE ▸ hA1.m
  have v283 : env.vars 283 = BitVec.ofNat 64 ((g 281).toNat / (env.vars 201).toNat) := by
    rw [e201, ← hE]; show blG g 283 = _; unfold blG; exact divG_283 g _ _
  have v284 : env.vars 284 = BitVec.ofNat 64 ((g 281).toNat % (env.vars 201).toNat) := by
    rw [e201, ← hE]; show blG g 284 = _; unfold blG; exact divG_284 g _ _
  have v285 : env.vars 285 =
      BitVec.ofNat 64 ((BinOp.apply .add .W64 (g 203) (g 281)).toNat / (env.vars 201).toNat) := by
    rw [e201, ← hE]; show blG g 285 = _; unfold blG; exact divG_285 g _ _
  have v286 : env.vars 286 =
      BitVec.ofNat 64 ((BinOp.apply .add .W64 (g 203) (g 281)).toNat % (env.vars 201).toNat) := by
    rw [e201, ← hE]; show blG g 286 = _; unfold blG; exact divG_286 g _ _
  have y2 : (Sym.bin .add .W64 (.var 203) (.var 281)).eval env = BinOp.apply .add .W64 (g 203) (g 281) := by
    show BinOp.apply .add .W64 (env.vars 203) (env.vars 281) = _
    rw [e 203 (by decide), e 281 (by decide)]
  -- the second division, `divl` or `div`, to the walks' ends
  have second : ∀ {S S1 : SState} {d0 : Nat} {c0 c1 : List (SBool × Bool)} {s2 : MachineState},
      d0 ∉ near2006 → run code jt stopsD d0 S = some [⟨c0, S1, .stuck 1613⟩,
        ⟨(.not (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.bin .add .W64 (.var 203) (.var 281))
          (.var 201)) (.lit 32)) (.lit 0)), false) :: c1, S1, .stuck 1643⟩] →
      s2.pc = Host.addrOf (k + d0) → Match env S s2.data →
      S1.reg .rax = some (.bin .add .W64 (.var 203) (.var 281)) → S1.reg .rdx = some (.lit 0) →
      S1.reg .r8 = some (.var 201) →
      ∀ {L1 L2 : List Leaf}, run code jt stopsD 1614 (afterDiv 285 286 S1) = some L1 →
      run code jt stopsD 1644 (afterDiv 285 286 S1) = some L2 →
      AllOf (fun lf => lf.stop.RetOk env k) L1 → AllOf (fun lf => lf.stop.RetOk env k) L2 →
      (∀ lf ∈ L1, lf ∈ blTail) → (∀ lf ∈ L2, lf ∈ blTail) → Eventually (step1 Host.exe) R s2 := by
    intro S S1 d0 c0 c1 s2 hd0 hw hpc hm ra rd r8 L1 L2 h1 h2 t1 t2 m1 m2
    refine walk_thenB (hi := hd0) hp hw hwf ⟨trivial, trivial, trivial⟩ hpc hm
      ⟨fun s3 ⟨hm3, _, hpc3⟩ => ?_, fun s3 ⟨hm3, hc3, hpc3⟩ => ?_, trivial⟩
    · refine divStepG (Or.inr rfl) (d := 1613) hp code1613 hpc3 hm3 ra rd r8
        (y := BinOp.apply .add .W64 (g 203) (g 281)) (by rw [low64_toNat, y2]) (low64_toNat _) hs'
        v285 v286 fun s4 hpc4 hm4 => ?_
      exact hp.walkFrom (F := fence2006Serial) (i := 1614) (by decide +kernel) h1 hwf (fun _ h => mem_of_allOf t1 h) hpc4 hm4
        fun lf hlf => c lf (m1 lf hlf)
    · have ht : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
          ((Sym.bin .add .W64 (.var 203) (.var 281)).eval env) (env.vars 201)) (BitVec.ofNat 64 32))
          (BitVec.ofNat 64 0) = true := true_of_not_false hc3.1
      rw [y2] at ht
      obtain ⟨hy, h201⟩ := lt32_of_cond ht
      refine divStepG (Or.inl rfl) (d := 1643) hp code1643 hpc3 hm3 ra rd r8
        (y := BinOp.apply .add .W64 (g 203) (g 281)) (by rw [y2]; exact low32_of_lt hy)
        (low32_of_lt h201) hs' v285 v286 fun s4 hpc4 hm4 => ?_
      exact hp.walkFrom (F := fence2006Serial) (i := 1644) (by decide +kernel) h2 hwf (fun _ h => mem_of_allOf t2 h) hpc4 hm4
        fun lf hlf => c lf (m2 lf hlf)
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := wBl_regs
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := wBl2_regs
  have y1 : (Sym.var 281).eval env = g 281 := e 281 (by decide)
  refine walk_thenB hp wBl hwf ⟨trivial, trivial, trivial⟩ hA1.pc hm0
    ⟨fun s1 ⟨hm, hc, hpc⟩ => ?_, fun s1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- `divl`: `c (n - 6)` and `segs` below `2 ^ 32`
    have ht : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
        ((Sym.var 281).eval env) (env.vars 201)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hc.1
    rw [y1] at ht
    obtain ⟨h281, h201⟩ := lt32_of_cond ht
    refine divStepG (Or.inl rfl) (d := 1633) hp code1633 hpc hm r0 r1 r2 (y := g 281)
      (by show (low .W32 (UnOp.apply .trunc .W32 ((Sym.var 281).eval env))).toNat = _
          rw [y1]; exact low32_trunc_of_lt h281)
      (low32_of_lt h201) hs' v283 v284 fun s2 hpc2 hm2 => ?_
    exact second (by decide +kernel) wBl32 hpc2 hm2 q0 q1 q2 wBl32a wBl32b ⟨trivial, trivial, trivial⟩
      ⟨trivial, trivial, trivial⟩ (fun lf h => mem_blTail.1 (by rw [wBl32a]; exact h))
      (fun lf h => mem_blTail.2.1 (by rw [wBl32b]; exact h))
  · -- `div`
    refine divStepG (Or.inr rfl) (d := 1628) hp code1628 hpc hm r3 r4 r5 (y := g 281)
      (by rw [low64_toNat, y1]) (low64_toNat _) hs' v283 v284 fun s2 hpc2 hm2 => ?_
    exact second (by decide +kernel) wBl64 hpc2 hm2 q3 q4 q5 wBl64a wBl64b ⟨trivial, trivial, trivial⟩
      ⟨trivial, trivial, trivial⟩ (fun lf h => mem_blTail.2.2.1 (by rw [wBl64a]; exact h))
      (fun lf h => mem_blTail.2.2.2 (by rw [wBl64b]; exact h))

omit [Host] in
/-- A leaf in one of the walks of `bzTail`. -/
theorem mem_bzTail {lf : Leaf} :
    (lf ∈ (run code jt stopsD 1703 (afterDiv 285 286 wBz32.S0)).getD [] → lf ∈ bzTail) ∧
    (lf ∈ (run code jt stopsD 1697 (afterDiv 285 286 wBz32.S1)).getD [] → lf ∈ bzTail) ∧
    (lf ∈ (run code jt stopsD 1703 (afterDiv 285 286 wBz64.S0)).getD [] → lf ∈ bzTail) ∧
    (lf ∈ (run code jt stopsD 1697 (afterDiv 285 286 wBz64.S1)).getD [] → lf ∈ bzTail) := by
  unfold bzTail
  simp only [List.mem_append]
  exact ⟨fun h => .inl (.inl (.inl h)), fun h => .inl (.inl (.inr h)), fun h => .inl (.inr h), fun h => .inr h⟩

omit [Host] in
/-- A leaf in one of the walks of `beTail`. -/
theorem mem_beTail {lf : Leaf} :
    (lf ∈ (run code jt stopsD 1703 (afterDiv 285 286 wBe.S1)).getD [] → lf ∈ beTail) ∧
    (lf ∈ (run code jt stopsD 1697 (afterDiv 285 286 wBe.S2)).getD [] → lf ∈ beTail) := by
  unfold beTail
  simp only [List.mem_append]
  exact ⟨fun h => .inl h, fun h => .inr h⟩

omit [Host] in
/-- The parity test (`testb $1`). -/
theorem odd_eval [Host] {env : Env} : (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.var 201) (.lit 1)) (.lit
    0))).eval env =
    decide ((env.vars 201).toNat % 2 = 1) := by
  have h : ((env.vars 201).setWidth 8 &&& 1#8 == 0#8) = decide ((env.vars 201).toNat % 2 = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_setWidth]
    show _ &&& 1 = 0 ↔ _
    rw [Nat.and_one_is_mod]
    omega
  have e : (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.var 201) (.lit 1)) (.lit 0))).eval env =
      !((env.vars 201).setWidth 8 &&& 1#8 == 0#8) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
      BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 64 by decide), BitVec.setWidth_eq]
    rfl
  rw [e, h, Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- **The last bound's division** of `segs (n - 6)` along the 32-bit path (`t`), to a walk's ends `L` in `Tl`. -/
theorem last32 {env : Env} (hp : PlacedBut 2006 code k) (hwf : env.WFRo) {y : BitVec 64} (hs' : env.vars 201 ≠ 0)
    (y4 : (Sym.bin .mul .W64 (.var 203) (.var 201)).eval env = y)
    (v285 : env.vars 285 = BitVec.ofNat 64 (y.toNat / (env.vars 201).toNat))
    (v286 : env.vars 286 = BitVec.ofNat 64 (y.toNat % (env.vars 201).toNat)) {Tl : List Leaf} {R : MachineState → Prop}
    (c : ∀ lf ∈ Tl, ∀ st', lf.Holds env k st' → Eventually (step1 Host.exe) R st') {S : SState} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + 1702)) (hm : Match env S s.data)
    (ra : S.reg .rax = some (.un .trunc .W32 (.bin .mul .W64 (.var 203) (.var 201)))) (rd : S.reg .rdx = some (.lit 0))
    (r8 : S.reg .r8 = some (.var 201))
    (ht : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
      ((Sym.bin .mul .W64 (.var 203) (.var 201)).eval env) (env.vars 201)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true)
    {L : List Leaf} (hw : run code jt stopsD 1703 (afterDiv 285 286 S) = some L)
    (t : AllOf (fun lf => lf.stop.RetOk env k) L) (m : ∀ lf ∈ L, lf ∈ Tl) : Eventually (step1 Host.exe) R s := by
  rw [y4] at ht
  obtain ⟨hy, h201⟩ := lt32_of_cond ht
  refine divStepG (Or.inl rfl) (d := 1702) hp code1702 hpc hm ra rd r8 (y := y)
    (by show (low .W32 (UnOp.apply .trunc .W32 ((Sym.bin .mul .W64 (.var 203) (.var 201)).eval env))).toNat = _
        rw [y4]; exact low32_trunc_of_lt hy)
    (low32_of_lt h201) hs' v285 v286 fun s4 hpc4 hm4 => ?_
  exact hp.walkFrom (F := fence2006Serial) (i := 1703) (by decide +kernel) hw hwf (fun _ h => mem_of_allOf t h) hpc4 hm4 fun lf hlf => c lf (m lf hlf)

/-- The same along the 64-bit path. -/
theorem last64 {env : Env} (hp : PlacedBut 2006 code k) (hwf : env.WFRo) {y : BitVec 64} (hs' : env.vars 201 ≠ 0)
    (y4 : (Sym.bin .mul .W64 (.var 203) (.var 201)).eval env = y)
    (v285 : env.vars 285 = BitVec.ofNat 64 (y.toNat / (env.vars 201).toNat))
    (v286 : env.vars 286 = BitVec.ofNat 64 (y.toNat % (env.vars 201).toNat)) {Tl : List Leaf} {R : MachineState → Prop}
    (c : ∀ lf ∈ Tl, ∀ st', lf.Holds env k st' → Eventually (step1 Host.exe) R st') {S : SState} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + 1696)) (hm : Match env S s.data)
    (ra : S.reg .rax = some (.bin .mul .W64 (.var 203) (.var 201))) (rd : S.reg .rdx = some (.lit 0))
    (r8 : S.reg .r8 = some (.var 201)) {L : List Leaf} (hw : run code jt stopsD 1697 (afterDiv 285 286 S) = some L)
    (t : AllOf (fun lf => lf.stop.RetOk env k) L) (m : ∀ lf ∈ L, lf ∈ Tl) : Eventually (step1 Host.exe) R s := by
  refine divStepG (Or.inr rfl) (d := 1696) hp code1696 hpc hm ra rd r8 (y := y) (by rw [low64_toNat, y4])
    (low64_toNat _) hs' v285 v286 fun s4 hpc4 hm4 => ?_
  exact hp.walkFrom (F := fence2006Serial) (i := 1697) (by decide +kernel) hw hwf (fun _ h => mem_of_allOf t h) hpc4 hm4 fun lf hlf => c lf (m lf hlf)

/-- **The last bounds' divisions** (`bz`, 1657) of an odd count: with the ghosts 283 to 286 the quotients and
remainders of `c (n - 6)` and `segs (n - 6)` by `segs` (`bzG`), the machine reaches
one of the walks' ends (`bzTail`), from the template at the new ghosts (`cont`). -/
theorem bz_walk (hp : PlacedBut 2006 code k) (hA : At2 k m0 fsz Out H bz P g st rel) (hs : g 201 ≠ 0)
    (hodd : (g 201).toNat % 2 = 1)
    (hH : ∀ g' j x a, 283 ≤ j → j ≤ 286 → (H (setG g' j x) a ↔ H g' a))
    (hP : ∀ g' j x d, 283 ≤ j → j ≤ 286 → P g' d → P (setG g' j x) d) {R : MachineState → Prop}
    (cont : At2 k m0 fsz Out H bz P (bzG g) st rel → ∀ lf ∈ bzTail, ∀ st',
      lf.Holds (bz.envAt k (bzG g) st.data) k st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h1 : At2 k m0 fsz Out H bz P (bzG g) st rel := At2.divG hA bz_free hH hP _ _
  have c := cont h1
  generalize hE : bz.envAt k (bzG g) st.data = env at c
  have e : ∀ j, j < 283 ∨ 286 < j → env.vars j = g j := fun j hj => by
    rw [← hE]; show bzG g j = g j; unfold bzG; exact divG_low g _ _ hj
  have e201 := e 201 (by decide)
  have hs' : env.vars 201 ≠ 0 := by rw [e201]; exact hs
  have hwf : env.WFRo := hE ▸ h1.wf
  have hm0 : Match env bz.S st.data := hE ▸ h1.m
  have v283 : env.vars 283 =
      BitVec.ofNat 64 ((BinOp.apply .mul .W64 (g 282) (g 203)).toNat / (env.vars 201).toNat) := by
    rw [e201, ← hE]; show bzG g 283 = _; unfold bzG; exact divG_283 g _ _
  have v284 : env.vars 284 =
      BitVec.ofNat 64 ((BinOp.apply .mul .W64 (g 282) (g 203)).toNat % (env.vars 201).toNat) := by
    rw [e201, ← hE]; show bzG g 284 = _; unfold bzG; exact divG_284 g _ _
  have v285 : env.vars 285 =
      BitVec.ofNat 64 ((BinOp.apply .mul .W64 (g 203) (g 201)).toNat / (env.vars 201).toNat) := by
    rw [e201, ← hE]; show bzG g 285 = _; unfold bzG; exact divG_285 g _ _
  have v286 : env.vars 286 =
      BitVec.ofNat 64 ((BinOp.apply .mul .W64 (g 203) (g 201)).toNat % (env.vars 201).toNat) := by
    rw [e201, ← hE]; show bzG g 286 = _; unfold bzG; exact divG_286 g _ _
  have y3 : (Sym.bin .mul .W64 (.var 282) (.var 203)).eval env = BinOp.apply .mul .W64 (g 282) (g 203) := by
    show BinOp.apply .mul .W64 (env.vars 282) (env.vars 203) = _
    rw [e 282 (by decide), e 203 (by decide)]
  have y4 : (Sym.bin .mul .W64 (.var 203) (.var 201)).eval env = BinOp.apply .mul .W64 (g 203) (g 201) := by
    show BinOp.apply .mul .W64 (env.vars 203) (env.vars 201) = _
    rw [e 203 (by decide), e 201 (by decide)]
  have hpar : (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.var 201) (.lit 1)) (.lit 0))).eval env = true := by
    rw [odd_eval, e201]
    exact decide_eq_true hodd
  obtain ⟨r0, r1, r2, -⟩ := wBz_regs
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := wBz2_regs
  refine walk_thenB hp wBz hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ h1.pc hm0
    ⟨fun s1 ⟨hm, hc, hpc⟩ => ?_, fun s1 ⟨hm, _, hpc⟩ => ?_, fun s1 ⟨_, hc, _⟩ => absurd (hc.2.1.symm.trans hpar) (by decide),
      fun s1 ⟨_, hc, _⟩ => absurd (hc.2.1.symm.trans hpar) (by decide), trivial⟩
  · -- an odd count, `divl`
    have ht : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
        ((Sym.bin .mul .W64 (.var 282) (.var 203)).eval env) (env.vars 201)) (BitVec.ofNat 64 32))
        (BitVec.ofNat 64 0) = true := hc.1
    rw [y3] at ht
    obtain ⟨hy, h201⟩ := lt32_of_cond ht
    refine divStepG (Or.inl rfl) (d := 1680) hp code1680 hpc hm r0 r1 r2
      (y := BinOp.apply .mul .W64 (g 282) (g 203)) (by rw [y3]; exact low32_of_lt hy)
      (low32_of_lt h201) hs' v283 v284 fun s2 hpc2 hm2 => ?_
    refine walk_thenB hp wBz32 hwf ⟨trivial, trivial, trivial⟩ hpc2 hm2
      ⟨fun s3 ⟨hm3, hc3, hpc3⟩ => last32 hp hwf hs' y4 v285 v286 c hpc3 hm3 q0 q1 q2 hc3.1 wBz32a ⟨trivial, trivial⟩
        (fun lf h => mem_bzTail.1 (by rw [wBz32a]; exact h)),
        fun s3 ⟨hm3, _, hpc3⟩ => last64 hp hwf hs' y4 v285 v286 c hpc3 hm3 q3 q4 q5 wBz32b ⟨trivial, trivial⟩
        (fun lf h => mem_bzTail.2.1 (by rw [wBz32b]; exact h)), trivial⟩
  · -- an odd count, `div`
    refine divStepG (Or.inr rfl) (d := 1673) hp code1673 hpc hm r0 r1 r2
      (y := BinOp.apply .mul .W64 (g 282) (g 203)) (by rw [low64_toNat, y3]) (low64_toNat _) hs'
      v283 v284 fun s2 hpc2 hm2 => ?_
    refine walk_thenB hp wBz64 hwf ⟨trivial, trivial, trivial⟩ hpc2 hm2
      ⟨fun s3 ⟨hm3, hc3, hpc3⟩ => last32 hp hwf hs' y4 v285 v286 c hpc3 hm3 q6 q7 q8 hc3.1 wBz64a ⟨trivial, trivial⟩
        (fun lf h => mem_bzTail.2.2.1 (by rw [wBz64a]; exact h)),
        fun s3 ⟨hm3, _, hpc3⟩ => last64 hp hwf hs' y4 v285 v286 c hpc3 hm3 q9 q10 q11 wBz64b ⟨trivial, trivial⟩
        (fun lf h => mem_bzTail.2.2.2 (by rw [wBz64b]; exact h)), trivial⟩

/-- **The last bounds' divisions** (`bzE`, 1657) of an even count: with the ghosts 283 to 286 the quotients and
remainders of `c (n - 6)` and `segs (n - 6)` by `segs` (`bzG`), the machine reaches
one of the walks' ends (`beTail`), from the template at the new ghosts (`cont`). -/
theorem bzE_walk (hp : PlacedBut 2006 code k) (hA : At2 k m0 fsz Out H bzE P g st rel) (hs : g 201 ≠ 0)
    (heven : (g 201).toNat % 2 = 0)
    (hH : ∀ g' j x a, 283 ≤ j → j ≤ 286 → (H (setG g' j x) a ↔ H g' a))
    (hP : ∀ g' j x d, 283 ≤ j → j ≤ 286 → P g' d → P (setG g' j x) d) {R : MachineState → Prop}
    (cont : At2 k m0 fsz Out H bzE P (bzG g) st rel → ∀ lf ∈ beTail, ∀ st',
      lf.Holds (bzE.envAt k (bzG g) st.data) k st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h1 : At2 k m0 fsz Out H bzE P (bzG g) st rel := At2.divG hA bzE_free hH hP _ _
  have c := cont h1
  generalize hE : bzE.envAt k (bzG g) st.data = env at c
  have e : ∀ j, j < 283 ∨ 286 < j → env.vars j = g j := fun j hj => by
    rw [← hE]; show bzG g j = g j; unfold bzG; exact divG_low g _ _ hj
  have e201 := e 201 (by decide)
  have hs' : env.vars 201 ≠ 0 := by rw [e201]; exact hs
  have hwf : env.WFRo := hE ▸ h1.wf
  have hm0 : Match env bzE.S st.data := hE ▸ h1.m
  have v285 : env.vars 285 =
      BitVec.ofNat 64 ((BinOp.apply .mul .W64 (g 203) (g 201)).toNat / (env.vars 201).toNat) := by
    rw [e201, ← hE]; show bzG g 285 = _; unfold bzG; exact divG_285 g _ _
  have v286 : env.vars 286 =
      BitVec.ofNat 64 ((BinOp.apply .mul .W64 (g 203) (g 201)).toNat % (env.vars 201).toNat) := by
    rw [e201, ← hE]; show bzG g 286 = _; unfold bzG; exact divG_286 g _ _
  have y4 : (Sym.bin .mul .W64 (.var 203) (.var 201)).eval env = BinOp.apply .mul .W64 (g 203) (g 201) := by
    show BinOp.apply .mul .W64 (env.vars 203) (env.vars 201) = _
    rw [e 203 (by decide), e 201 (by decide)]
  have hpar : (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.var 201) (.lit 1)) (.lit 0))).eval env = false := by
    rw [odd_eval, e201]
    exact decide_eq_false (by omega)
  obtain ⟨-, -, -, r3, r4, r5, r6, r7, r8⟩ := wBz_regs
  exact walk_thenB hp wBe hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ h1.pc hm0
    ⟨fun s1 ⟨_, hc, _⟩ => absurd (hc.2.1.symm.trans hpar) (by decide),
      fun s1 ⟨_, hc, _⟩ => absurd (hc.2.1.symm.trans hpar) (by decide),
      fun s1 ⟨hm, hc, hpc⟩ => last32 hp hwf hs' y4 v285 v286 c hpc hm r3 r4 r5 hc.1 wBzE32 ⟨trivial, trivial⟩
        (fun lf h => mem_beTail.1 (by rw [wBzE32]; exact h)),
      fun s1 ⟨hm, _, hpc⟩ => last64 hp hwf hs' y4 v285 v286 c hpc hm r6 r7 r8 wBzE64 ⟨trivial, trivial⟩
        (fun lf h => mem_beTail.2 (by rw [wBzE64]; exact h)), trivial⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
