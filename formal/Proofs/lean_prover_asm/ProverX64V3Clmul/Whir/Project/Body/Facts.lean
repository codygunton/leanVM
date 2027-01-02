module

public import ProverX64V3Clmul.Whir.Project.Body.Cuts3
public import ProverX64V3Clmul.Whir.Project.Num

/-!
# The closure of `Terms::project`: what every cut knows

- `Pt`: the six blocks. `G`: the value of each ghost of the job and of the task, and the blocks' places; `Gh`: a cut's ghosts have these values.
- `Tk`: the closure is called for task `t`, in the memory of the job. `Nums`: the numbers of the task.
- `Tk.regs`, `ali_ok`: the regions and the aliases of every cut of the closure, from `Gh`. `Tk.known`: memory holds the words that every cut knows.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk

@[expose] public section

/-- The blocks: the dots, the sums, the pending dots, the pending fold, the mass, the row. -/
structure Pt where
  q : BitVec 64 := 0
  s : BitVec 64 := 0
  d : BitVec 64 := 0
  f : BitVec 64 := 0
  m : BitVec 64 := 0
  r : BitVec 64 := 0

/-! ## The numbers of a task -/

section
variable (y : Project.Lay) (t : Nat)

def nB : Nat := y.T.nBlocks
/-- The lane, the first block, the end, the length of the range. -/
def ln : Nat := t / y.nR
def lo : Nat := bLo y.per y.nR t
def hi : Nat := bHi y.T.nBlocks y.per y.nR t
def len : Nat := hi y t - lo y t

/-- The task has repeat tags. -/
def hasRep : Prop := ln y t * nB y + hi y t ≤ y.T.repeats.size
instance : Decidable (hasRep y t) := inferInstanceAs (Decidable (_ ≤ _))
def nRep : Nat := if hasRep y t then len y t else 0
def repP : BitVec 64 := if hasRep y t then y.repp + BitVec.ofNat 64 (ln y t * nB y + lo y t) else 1

/-- The word before which the lane, or the range, begins. -/
def w0 : Nat := ln y t * 2 ^ y.T.laneVars
def w1 : Nat := w0 y t + 1024 * lo y t

end

/-- The address of constant `c`. -/
def cA [Kraken.Labels] (c : Nat) : BitVec 64 := addrOf (cstL.getD c ("", [], 0)).1

/-- **The value of a ghost** of the job, of the task, or of a block's place. -/
def G [Kraken.Labels] (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (j : Nat) : BitVec 64 :=
  match j with
  | 18 => gotAddr "malloc"
  | 19 => gotAddr "memset"
  | 20 => gotAddr "memcpy"
  | 21 => y.f
  | 22 => o
  | 23 => y.tp
  | 24 => BitVec.ofNat 64 t
  | 25 => BitVec.ofNat 64 y.nR
  | 26 => BitVec.ofNat 64 y.per
  | 27 => BitVec.ofNat 64 (nB y)
  | 28 => y.sp
  | 29 => BitVec.ofNat 64 y.stack.size
  | 30 => BitVec.ofNat 64 (2 ^ y.T.laneVars)
  | 31 => BitVec.ofNat 64 y.P
  | 32 => y.repp
  | 33 => BitVec.ofNat 64 y.T.repeats.size
  | 34 => y.pp
  | 35 => y.rp
  | 36 => y.nrp
  | 37 => y.perp
  | 38 => y.nbp
  | 39 => y.lbp
  | 40 => y.lowp
  | 41 => y.ntp
  | 42 => y.tp + BitVec.ofNat 64 8
  | 43 => y.tp + BitVec.ofNat 64 32
  | 44 => y.tp + BitVec.ofNat 64 56
  | 45 => y.tp + BitVec.ofNat 64 80
  | 46 => y.tp + BitVec.ofNat 64 104
  | 47 => y.tp + BitVec.ofNat 64 120
  | 48 => y.gp
  | 49 => BitVec.ofNat 64 y.T.gamma.size
  | 50 => y.rgp
  | 51 => BitVec.ofNat 64 y.T.ranges.length
  | 52 => BitVec.ofNat 64 y.T.laneVars
  | 53 => BitVec.ofNat 64 y.nT
  | 54 => y.rp + BitVec.ofNat 64 32
  | 55 => y.rp + BitVec.ofNat 64 64
  | 56 => y.rp + BitVec.ofNat 64 112
  | 57 => y.nibp
  | 58 => y.ehp
  | 59 => BitVec.ofNat 64 y.ring.first
  | 60 => BitVec.ofNat 64 (ln y t)
  | 61 => BitVec.ofNat 64 (t % y.nR)
  | 62 => BitVec.ofNat 64 (lo y t)
  | 63 => BitVec.ofNat 64 (hi y t)
  | 64 => BitVec.ofNat 64 (len y t)
  | 65 => BitVec.ofNat 64 (y.P * len y t)
  | 66 => y.sp + BitVec.ofNat 64 (8 * w0 y t)
  | 67 => BitVec.ofNat 64 (nRep y t)
  | 68 => repP y t
  | 69 => BitVec.ofNat 64 (1024 * len y t)
  | 70 => b.q
  | 71 => b.s
  | 72 => b.d
  | 73 => b.f
  | 74 => b.m
  | 75 => b.r
  | 76 => y.sp + BitVec.ofNat 64 (8 * w1 y t)
  | j => cA (j - 80)

/-- **A cut's ghosts below `93`.** -/
def Gh [Kraken.Labels] (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (g : Nat → BitVec 64) : Prop := ∀ j, 18 ≤ j → j < 93 → g j = G y t o b j

/-- The numeric ghosts. -/
structure Nv (y : Project.Lay) (t : Nat) (g : Nat → BitVec 64) : Prop where
  v24 : (g 24).toNat = t
  v25 : (g 25).toNat = y.nR
  v26 : (g 26).toNat = y.per
  v27 : (g 27).toNat = nB y
  v29 : (g 29).toNat = y.stack.size
  v30 : (g 30).toNat = 2 ^ y.T.laneVars
  v31 : (g 31).toNat = y.P
  v33 : (g 33).toNat = y.T.repeats.size
  v49 : (g 49).toNat = y.T.gamma.size
  v51 : (g 51).toNat = y.T.ranges.length
  v52 : (g 52).toNat = y.T.laneVars
  v53 : (g 53).toNat = y.nT
  v59 : (g 59).toNat = y.ring.first
  v60 : (g 60).toNat = ln y t
  v61 : (g 61).toNat = t % y.nR
  v62 : (g 62).toNat = lo y t
  v63 : (g 63).toNat = hi y t
  v64 : (g 64).toNat = len y t
  v65 : (g 65).toNat = y.P * len y t
  v67 : (g 67).toNat = nRep y t
  v69 : (g 69).toNat = 1024 * len y t

/-- **The numbers of the task.** -/
structure Nums (y : Project.Lay) (t : Nat) : Prop where
  lane : 2 ^ y.T.laneVars = 1024 * nB y
  st : y.stack.size < 2 ^ 61
  lnB : w0 y t + 1024 * nB y ≤ y.stack.size
  loS : lo y t = y.per * (t % y.nR)
  hiS : hi y t = min ((t % y.nR + 1) * y.per) (nB y)
  lohi : lo y t < hi y t
  hiB : hi y t ≤ nB y
  P0 : 0 < y.P
  nR0 : 0 < y.nR
  nRt : t % y.nR < y.nR
  nRl : y.nR ≤ nB y
  PB : nB y * y.P < 2 ^ 58
  rg : y.T.ranges.length < 2 ^ 58
  nT : y.nT = y.T.ranges.length + 192
  rep : y.T.repeats.size < 2 ^ 64
  gam : y.T.gamma.size < 2 ^ 61
  tt : t < 2 ^ 64
  lv : y.T.laneVars < 64
  per : 0 < y.per ∧ y.per ≤ nB y
  first : y.ring.first = y.T.ranges.length

section
variable [Host]

/-- **The closure is called for task `t`**, its result's place `o`, in the job's memory. -/
structure Tk (x : Fx) (k kf ka kd : Nat) (y : Project.Lay) (t : Nat) (o : BitVec 64) : Prop where
  ok : Ok x
  F : x.F = 11984
  room : x.c.rt.budget + 1904 + 11984 ≤ x.S1
  rd : ∀ q, y.Rd q → x.Rd q
  inm : y.In x.m0.dmem
  sh : ∃ nL, Shape y nL
  ht : t < y.n
  got : ∀ l ∈ ["malloc", "memset", "memcpy", "free"], In x.Rd (gotAddr l) 8 ∧ W8 x.m0.dmem (gotAddr l) (Kraken.label! l).toBitVec
  pc : Placed ProjectClosure0.code k
  pf : Placed BasisFlush.code kf
  pa : Placed Isa.RustcRustAlloc.code ka
  pd : Placed BasisProjectionProjection.code kd
  stp : ∀ s, ClaimNull (projCalls k) s → x.c.stp s

end

end

public section

/-! ## The ghosts -/

section
variable [Kraken.Labels] {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {g : Nat → BitVec 64}

theorem Gh.nv (h : Gh y t o b g) (n : Nums y t) : Nv y t g := by
  have e : ∀ {j v : Nat}, 18 ≤ j → j < 93 → G y t o b j = BitVec.ofNat 64 v → v < 2 ^ 64 → (g j).toNat = v := fun h1 h2 h3 h4 ↦ by
    rw [h _ h1 h2, h3]; exact ChunkWalk.toNat_ofNat_of h4
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := n
  have hP : y.P ≤ nB y * y.P := Nat.le_mul_of_pos_left _ (by omega)
  have hB : nB y ≤ nB y * y.P := Nat.le_mul_of_pos_right _ h8
  have hl : len y t ≤ nB y := by unfold len; omega
  have hPl : y.P * len y t ≤ nB y * y.P := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hl
  have hln : ln y t ≤ w0 y t := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hr : nRep y t ≤ nB y := by unfold nRep; split <;> omega
  constructor <;> refine e (by decide) (by decide) rfl ?_ <;> omega

/-- **An edge keeps the ghosts**, if what it sets has the ghosts' values. -/
theorem Gh.next (h : Gh y t o b g) {E : Env} (hE : E.vars = g) {σ : List (Nat × Sym)} (hσ : ∀ p ∈ σ, p.1 < 93 → p.2.eval E = G y t o b p.1) : Gh y t o b (gOf σ E) := fun j h1 h2 ↦ by
  show (sv σ j).eval E = _
  unfold sv
  cases hl : σ.lookup j with
  | none => show E.vars j = _; rw [hE]; exact h j h1 h2
  | some s =>
    have := hσ (j, s) (by
      induction σ with
      | nil => cases hl
      | cons p σ ih =>
        rw [List.lookup_cons] at hl
        split at hl
        · rename_i hp
          have hp : j = p.1 := by simpa using hp
          cases hl
          exact List.mem_cons.mpr (.inl (by rw [hp]))
        · exact List.mem_cons_of_mem _ (ih (fun p hp ↦ hσ p (List.mem_cons_of_mem _ hp)) hl)) h2
    exact this

end

/-! ## The regions of every cut -/

theorem in_sub {X : BitVec 64 → Prop} {b : BitVec 64} {n o n' : Nat} (h : In X b n) (ho : o + n' ≤ n) (h0 : 0 < n') : In X (b + BitVec.ofNat 64 o) n' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h0, fun i hi ↦ by rw [shift_add]; exact h3 _ (by omega)⟩
  unfold NoWrap at h1 ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The bytes of a whole range. -/
theorem in_of {X : BitVec 64 → Prop} {b : BitVec 64} {n : Nat} (h1 : NoWrap b n) (h2 : 0 < n) (h : ∀ q, InRange b n q → X q) : In X b n :=
  ⟨h1, h2, fun _ hi ↦ h _ (sub_range h1 hi)⟩

section
variable [Kraken.Labels] {x : Fx} {y : Project.Lay}

theorem objIn {d : DataMem} (hm : y.In d) (hr : ∀ q, y.Rd q → x.Rd q) {o : BitVec 64 × List Nat} (ho : o ∈ y.objs) (h0 : 0 < o.2.length) : In x.Rd o.1 (8 * o.2.length) :=
  in_of (hm.objs o ho).1 (by omega) fun q hq ↦ hr q (.inl ⟨o, ho, hq⟩)

theorem regIn {d : DataMem} (hm : y.In d) (hr : ∀ q, y.Rd q → x.Rd q) {o : BitVec 64 × List UInt8} (ho : o ∈ y.regs) (h0 : 0 < o.2.length) : In x.Rd o.1 o.2.length :=
  in_of (hm.regs o ho).1 h0 fun q hq ↦ hr q (.inr ⟨o, ho, hq⟩)

/-- A word of an object. -/
theorem objW {d : DataMem} (hm : y.In d) {o : BitVec 64 × List Nat} (ho : o ∈ y.objs) {i v : Nat} (hi : o.2[i]? = some v) : W8 d (o.1 + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 v) := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  have := (hm.objs o ho).2 i h
  rw [List.getD_eq_getElem _ _ h] at this
  exact W8.of_wordAt this

end

theorem cstL_ok : ∀ c ∈ cstL, c ∈ consts ∧ 0 < c.2.1.length := by
  refine fun c hc ↦ ⟨List.mem_of_mem_take hc, ?_⟩
  revert c; decide +kernel

theorem cst_get : ∀ i < 13, cstL[i]? = some (cstL.getD i ("", [], 0)) ∧ roL[19 + i]? = some (80 + i, (cstL.getD i ("", [], 0)).2.1.length) := by decide +kernel

theorem roL_len : roL.length = 32 := by decide +kernel

/-- The objects of the regions `4` to `19`. -/
def roO (y : Project.Lay) : List (Nat × BitVec 64 × List Nat) :=
  [(21, y.f, [y.nrp.toNat, y.perp.toNat, y.nbp.toNat, y.sp.toNat, y.stack.size, y.lbp.toNat, y.lowp.toNat, y.tp.toNat, y.ntp.toNat]), (36, y.nrp, [y.nR]), (37, y.perp, [y.per]),
    (38, y.nbp, [y.T.nBlocks]), (39, y.lbp, [2 ^ y.T.laneVars]), (40, y.lowp, [y.T.lowVars]), (41, y.ntp, [y.nT]), (42, y.tp + BitVec.ofNat 64 8, [y.gp.toNat, y.T.gamma.size]),
    (43, y.tp + BitVec.ofNat 64 32, [y.rgp.toNat, y.T.ranges.length]), (44, y.tp + BitVec.ofNat 64 56, [y.pp.toNat, y.P]), (45, y.tp + BitVec.ofNat 64 80, [y.rp.toNat, 1]),
    (46, y.tp + BitVec.ofNat 64 104, [y.repp.toNat, y.T.repeats.size]), (47, y.tp + BitVec.ofNat 64 120, [y.T.laneVars, y.T.lowVars]),
    (54, y.rp + BitVec.ofNat 64 32, [y.nibp.toNat, 3072, 128]), (55, y.rp + BitVec.ofNat 64 64, [y.ehp.toNat, y.T.nBlocks]), (56, y.rp + BitVec.ofNat 64 112, [y.ring.first])]

theorem roO_ok (y : Project.Lay) : ∀ p ∈ roO y, p.2 ∈ y.objs := by
  intro p hp
  simp only [roO, List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold Project.Lay.objs
  refine List.mem_append_left _ ?_
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

section
variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {g : Nat → BitVec 64}

/-- **The read-only regions of every cut are bytes that the claim reads.** -/
theorem Tk.ro (T : Tk x k kf ka kd y t o) (hg : Gh y t o b g) : ∀ p ∈ roL, In x.Rd (g p.1) p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · have hO : ∀ j n (q : Nat × BitVec 64 × List Nat), q ∈ roO y → 18 ≤ j → j < 93 → G y t o b j = q.2.1 → q.2.2.length = n → 0 < n → In x.Rd (g j) (8 * n) := fun j n q hq h1 h2 h3 h4 h5 ↦ by
      rw [hg _ h1 h2, h3, ← h4]; exact objIn T.inm T.rd (roO_ok y q hq) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hg 18 (by decide) (by decide)]; exact (T.got "malloc" (by simp)).1
    · rw [hg 19 (by decide) (by decide)]; exact (T.got "memset" (by simp)).1
    · rw [hg 20 (by decide) (by decide)]; exact (T.got "memcpy" (by simp)).1
    · exact hO 21 9 _ (List.mem_of_getElem? (i := 0) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 36 1 _ (List.mem_of_getElem? (i := 1) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 37 1 _ (List.mem_of_getElem? (i := 2) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 38 1 _ (List.mem_of_getElem? (i := 3) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 39 1 _ (List.mem_of_getElem? (i := 4) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 40 1 _ (List.mem_of_getElem? (i := 5) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 41 1 _ (List.mem_of_getElem? (i := 6) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 42 2 _ (List.mem_of_getElem? (i := 7) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 43 2 _ (List.mem_of_getElem? (i := 8) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 44 2 _ (List.mem_of_getElem? (i := 9) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 45 2 _ (List.mem_of_getElem? (i := 10) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 46 2 _ (List.mem_of_getElem? (i := 11) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 47 2 _ (List.mem_of_getElem? (i := 12) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 54 3 _ (List.mem_of_getElem? (i := 13) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 55 2 _ (List.mem_of_getElem? (i := 14) rfl) (by decide) (by decide) rfl rfl (by decide)
    · exact hO 56 1 _ (List.mem_of_getElem? (i := 15) rfl) (by decide) (by decide) rfl rfl (by decide)
  · obtain ⟨⟨c, i⟩, hc, rfl⟩ := List.mem_map.mp hp
    have hi := List.mem_zipIdx_iff_getElem?.mp hc
    simp only at hi
    have hl : i < 13 := by have := (List.getElem?_eq_some_iff.mp hi).1; exact this
    obtain ⟨h1, h2⟩ := cstL_ok c (List.mem_of_getElem? hi)
    have e : g (80 + i) = addrOf c.1 := by
      rw [hg _ (by omega) (by omega)]
      have : G y t o b (80 + i) = cA (80 + i - 80) := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [this, cA, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, hi]; rfl
    show In x.Rd (g (80 + i)) _
    rw [e]
    exact regIn T.inm T.rd (o := (addrOf c.1, c.2.1)) (List.mem_append_right _ (List.mem_map_of_mem (f := fun c : Label × List UInt8 × Nat ↦ (addrOf c.1, c.2.1)) h1)) h2

/-- The base of a region that every cut has. -/
theorem base_ro {B : Cut2} {rest : List (Nat × Nat)} (hB : B.rs = (17, 11992) :: (roL ++ rest)) {d : MachineData} {r : Nat} {p : Nat × Nat} (h : roL[r]? = some p) :
    (B.envAt k g d).base (r + 1) = g p.1 := by
  refine rs_base (p := p) ?_
  rw [hB, List.getElem?_cons_succ, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

/-- **The addresses by which the code finds the parts of the job.** -/
theorem ali_ok (hg : Gh y t o b g) {B : Cut2} {rest : List (Nat × Nat)} (hB : B.rs = (17, 11992) :: (roL ++ rest)) {d : MachineData} {al : List (Sym × Nat × Int)}
    (hal : B.aliases = al ++ jobA) (h : ∀ q ∈ al, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2) : AliasOk k B g d := by
  intro q hq
  rw [hal] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact h q hq
  have e0 : ∀ {r j n : Nat}, roL[r]? = some (j, n) → (Sym.var j).eval (B.envAt k g d) = (B.envAt k g d).base (r + 1) + BitVec.ofInt 64 0 := fun h ↦ by
    rw [base_ro (k := k) hB h]; exact (BitVec.add_zero _).symm
  have e1 : ∀ {r i j n c c' : Nat}, roL[r]? = some (j, n) → g j = g i + BitVec.ofNat 64 c' → (at_ i (c' + c)).eval (B.envAt k g d) = (B.envAt k g d).base (r + 1) + BitVec.ofInt 64 (c : Nat) :=
    fun {r i j n c c'} h h' ↦ by
      rw [base_ro (k := k) hB h, h', BitVec.ofInt_natCast, shift_add]; exact ChunkWalk.add64 _ _
  have f : ∀ {i j c' : Nat}, 18 ≤ i → i < 93 → 18 ≤ j → j < 93 → G y t o b j = G y t o b i + BitVec.ofNat 64 c' → g j = g i + BitVec.ofNat 64 c' := fun a1 a2 a3 a4 h ↦ by
    rw [hg _ a1 a2, hg _ a3 a4]; exact h
  simp only [jobA, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e0 (r := 3) rfl
  · exact e0 (r := 4) rfl
  · exact e0 (r := 5) rfl
  · exact e0 (r := 6) rfl
  · exact e0 (r := 7) rfl
  · exact e0 (r := 8) rfl
  · exact e0 (r := 9) rfl
  · exact e1 (r := 10) (i := 23) (c := 0) (c' := 8) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 10) (i := 23) (c := 8) (c' := 8) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 11) (i := 23) (c := 0) (c' := 32) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 11) (i := 23) (c := 8) (c' := 32) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 12) (i := 23) (c := 0) (c' := 56) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 12) (i := 23) (c := 8) (c' := 56) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 13) (i := 23) (c := 0) (c' := 80) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 13) (i := 23) (c := 8) (c' := 80) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 14) (i := 23) (c := 0) (c' := 104) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 14) (i := 23) (c := 8) (c' := 104) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 15) (i := 23) (c := 0) (c' := 120) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 15) (i := 23) (c := 8) (c' := 120) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 16) (i := 35) (c := 0) (c' := 32) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 16) (i := 35) (c := 8) (c' := 32) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 16) (i := 35) (c := 16) (c' := 32) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 17) (i := 35) (c := 0) (c' := 64) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 17) (i := 35) (c := 8) (c' := 64) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)
  · exact e1 (r := 18) (i := 35) (c := 0) (c' := 112) rfl (f (by decide) (by decide) (by decide) (by decide) rfl)

/-- **The regions of a cut**, from those that it has besides the job's: bytes that the closure reads, and bytes of its caller or parts of blocks that it writes. -/
theorem Tk.regsW (T : Tk x k kf ka kd y t o) (hg : Gh y t o b g) {B : Cut2} {W : List Write} {rd ow : List (Nat × Nat)} (hs : Walk.Shape { L0 with words := W } rd [] ow B)
    {new : List (BitVec 64 × Nat)} {d : MachineData} (hp : Hp x new d) (h1 : ∀ p ∈ rd, In x.Rd (g p.1) p.2) (h3 : ∀ p ∈ ow, In x.Wr (g p.1) p.2 ∨ Bl new (g p.1) p.2)
    (h4 : ow.Pairwise fun p p' ↦ Apart (g p.1) p.2 (g p'.1) p'.2) : Regs x B new g := by
  refine hs.regs T.F.symm (by show ∀ o ∈ [], _; simp) (fun p hp ↦ ?_) T.ok hp (fun p hp ↦ ?_) (by simp) h3 h4 (by simp)
  · have hc : ∀ i < 13, (cA i).toNat % (cstL.getD i ("", [], 1)).2.2 = 0 := fun i hi ↦ by
      have h := (cst_get i hi).1
      have := T.inm.aligned _ (cstL_ok _ (List.mem_of_getElem? h)).1
      have e : cstL.getD i ("", [], 1) = cstL.getD i ("", [], 0) := by
        rw [List.getD_eq_getElem?_getD, h]; rfl
      rw [cA, e]; exact this
    have hc' : ∀ i < 9, ∀ k, (cstL.getD i ("", [], 1)).2.2 = 2 ^ k → (g (80 + i)).toNat % 2 ^ k = 0 := fun i hi k hk ↦ by
      rw [hg _ (by omega) (by omega), ← hk]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hc _ (by decide)
    have hp : p ∈ [(20, 4), (21, 5), (22, 5), (23, 5), (24, 5), (25, 5), (26, 5), (27, 5), (28, 5)] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, _, (cst_get 0 (by decide)).2, hc' 0 (by decide) 4 rfl⟩
    · exact ⟨by decide, by decide, _, (cst_get 1 (by decide)).2, hc' 1 (by decide) 5 rfl⟩
    · exact ⟨by decide, by decide, _, (cst_get 2 (by decide)).2, hc' 2 (by decide) 5 rfl⟩
    · exact ⟨by decide, by decide, _, (cst_get 3 (by decide)).2, hc' 3 (by decide) 5 rfl⟩
    · exact ⟨by decide, by decide, _, (cst_get 4 (by decide)).2, hc' 4 (by decide) 5 rfl⟩
    · exact ⟨by decide, by decide, _, (cst_get 5 (by decide)).2, hc' 5 (by decide) 5 rfl⟩
    · exact ⟨by decide, by decide, _, (cst_get 6 (by decide)).2, hc' 6 (by decide) 5 rfl⟩
    · exact ⟨by decide, by decide, _, (cst_get 7 (by decide)).2, hc' 7 (by decide) 5 rfl⟩
    · exact ⟨by decide, by decide, _, (cst_get 8 (by decide)).2, hc' 8 (by decide) 5 rfl⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact T.ro hg p hp
    · exact h1 p hp

/-- The same with parts of blocks alone. -/
theorem Tk.regs (T : Tk x k kf ka kd y t o) (hg : Gh y t o b g) {B : Cut2} {W : List Write} {rd ow : List (Nat × Nat)} (hs : Walk.Shape { L0 with words := W } rd [] ow B)
    {new : List (BitVec 64 × Nat)} {d : MachineData} (hp : Hp x new d) (h1 : ∀ p ∈ rd, In x.Rd (g p.1) p.2) (h3 : ∀ p ∈ ow, Bl new (g p.1) p.2)
    (h4 : ow.Pairwise fun p p' ↦ Apart (g p.1) p.2 (g p'.1) p'.2) : Regs x B new g := T.regsW hg hs hp h1 (fun p hp ↦ .inr (h3 p hp)) h4

/-! ## The words that every cut knows -/

omit [Host] in
theorem ofNat_toNat (p : BitVec 64) : BitVec.ofNat 64 p.toNat = p := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
theorem cstW_ok : ∀ w ∈ cstW, 20 ≤ w.r ∧ w.r < 33 ∧ ∃ v, w.v = .lit v ∧ w.off + w.n ≤ (cstL.getD (w.r - 20) ("", [], 0)).2.1.length ∧
    ∀ i < w.n, (cstL.getD (w.r - 20) ("", [], 0)).2.1.getD (w.off + i) 0 = NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 v) i := by
  have h : (cstW.all fun w ↦ Nat.ble 20 w.r && Nat.blt w.r 33 && match w.v with
      | .lit v => Nat.ble (w.off + w.n) (cstL.getD (w.r - 20) ("", [], 0)).2.1.length &&
        (List.range w.n).all fun i ↦ (cstL.getD (w.r - 20) ("", [], 0)).2.1.getD (w.off + i) 0 == NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 v) i
      | _ => false) = true := by decide +kernel
  intro w hw
  have := List.all_eq_true.mp h w hw
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨h1, h2, ?_⟩
  split at h3
  · rename_i v hv
    simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h3
    exact ⟨v, hv, h3.1, h3.2⟩
  · cases h3

/-- **Memory holds the words that every cut knows**, at the entry. -/
theorem Tk.known (T : Tk x k kf ka kd y t o) (hg : Gh y t o b g) {B : Cut2} {rest : List (Nat × Nat)} (hB : B.rs = (17, 11992) :: (roL ++ rest)) :
    ∀ w ∈ jobW, ∀ i < w.n, x.m0.dmem.get? ((B.envAt k g x.m0).base w.r + BitVec.ofNat 64 (w.off + i)) = some (NativeRustcX64.Sym.byteOf (w.v.eval (B.envAt k g x.m0)) i) := by
  have E : ∀ {r j n c v : Nat} {s : Sym} {q : Nat × BitVec 64 × List Nat}, roL[r]? = some (j, n) → q ∈ roO y → 18 ≤ j → j < 93 → G y t o b j = q.2.1 → q.2.2[c]? = some v →
      s.eval (B.envAt k g x.m0) = BitVec.ofNat 64 v → ∀ i < 8, x.m0.dmem.get? ((B.envAt k g x.m0).base (r + 1) + BitVec.ofNat 64 (8 * c + i)) =
        some (NativeRustcX64.Sym.byteOf (s.eval (B.envAt k g x.m0)) i) := fun h hq a1 a2 a3 hv hs i hi ↦ by
    rw [base_ro (k := k) hB h, hg _ a1 a2, a3, hs]
    exact (objW T.inm (roO_ok y _ hq) hv).get hi
  have V : ∀ {j : Nat}, 18 ≤ j → j < 93 → (Sym.var j).eval (B.envAt k g x.m0) = G y t o b j := fun h1 h2 ↦ hg _ h1 h2
  have V' : ∀ {j : Nat} {p : BitVec 64}, 18 ≤ j → j < 93 → G y t o b j = p → (Sym.var j).eval (B.envAt k g x.m0) = BitVec.ofNat 64 p.toNat := fun h1 h2 h3 ↦ by
    rw [V h1 h2, h3, ofNat_toNat]
  have L : ∀ {l : Label} {r : Nat}, l ∈ ["malloc", "memset", "memcpy", "free"] → roL[r]? = some (18 + r, 8) → r < 3 → G y t o b (18 + r) = gotAddr l →
      ∀ i < 8, x.m0.dmem.get? ((B.envAt k g x.m0).base (r + 1) + BitVec.ofNat 64 (0 + i)) = some (NativeRustcX64.Sym.byteOf ((Sym.label l).eval (B.envAt k g x.m0)) i) := fun hl h hr h3 i hi ↦ by
    rw [base_ro (k := k) hB h, hg _ (by omega) (by omega), h3, Nat.zero_add]; exact (T.got _ hl).2 i hi
  obtain ⟨nL, hsh⟩ := T.sh
  have ten : (Sym.lit 10).eval (B.envAt k g x.m0) = BitVec.ofNat 64 y.T.lowVars := by rw [hsh.low]; rfl
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact L (r := 0) (by simp) rfl (by decide) rfl
    · exact L (r := 1) (by simp) rfl (by decide) rfl
    · exact L (r := 2) (by simp) rfl (by decide) rfl
    · exact E (r := 3) (c := 0) rfl (List.mem_of_getElem? (i := 0) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 3) (c := 1) rfl (List.mem_of_getElem? (i := 0) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 3) (c := 2) rfl (List.mem_of_getElem? (i := 0) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 3) (c := 3) rfl (List.mem_of_getElem? (i := 0) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 3) (c := 4) rfl (List.mem_of_getElem? (i := 0) rfl) (by decide) (by decide) rfl rfl (V (by decide) (by decide))
    · exact E (r := 3) (c := 5) rfl (List.mem_of_getElem? (i := 0) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 3) (c := 6) rfl (List.mem_of_getElem? (i := 0) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 3) (c := 7) rfl (List.mem_of_getElem? (i := 0) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 3) (c := 8) rfl (List.mem_of_getElem? (i := 0) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 4) (c := 0) rfl (List.mem_of_getElem? (i := 1) rfl) (by decide) (by decide) rfl rfl (V (by decide) (by decide))
    · exact E (r := 5) (c := 0) rfl (List.mem_of_getElem? (i := 2) rfl) (by decide) (by decide) rfl rfl (V (by decide) (by decide))
    · exact E (r := 6) (c := 0) rfl (List.mem_of_getElem? (i := 3) rfl) (by decide) (by decide) rfl rfl (V (by decide) (by decide))
    · exact E (r := 7) (c := 0) rfl (List.mem_of_getElem? (i := 4) rfl) (by decide) (by decide) rfl rfl (V (by decide) (by decide))
    · exact E (r := 8) (c := 0) rfl (List.mem_of_getElem? (i := 5) rfl) (by decide) (by decide) rfl rfl (ten)
    · exact E (r := 9) (c := 0) rfl (List.mem_of_getElem? (i := 6) rfl) (by decide) (by decide) rfl rfl (V (by decide) (by decide))
    · exact E (r := 10) (c := 0) rfl (List.mem_of_getElem? (i := 7) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 10) (c := 1) rfl (List.mem_of_getElem? (i := 7) rfl) (by decide) (by decide) rfl rfl (V (by decide) (by decide))
    · exact E (r := 11) (c := 0) rfl (List.mem_of_getElem? (i := 8) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 11) (c := 1) rfl (List.mem_of_getElem? (i := 8) rfl) (by decide) (by decide) rfl rfl (V (by decide) (by decide))
    · exact E (r := 12) (c := 0) rfl (List.mem_of_getElem? (i := 9) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 12) (c := 1) rfl (List.mem_of_getElem? (i := 9) rfl) (by decide) (by decide) rfl rfl (V (by decide) (by decide))
    · exact E (r := 13) (c := 0) rfl (List.mem_of_getElem? (i := 10) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 13) (c := 1) rfl (List.mem_of_getElem? (i := 10) rfl) (by decide) (by decide) rfl rfl (rfl)
    · exact E (r := 14) (c := 0) rfl (List.mem_of_getElem? (i := 11) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 14) (c := 1) rfl (List.mem_of_getElem? (i := 11) rfl) (by decide) (by decide) rfl rfl (V (by decide) (by decide))
    · exact E (r := 15) (c := 0) rfl (List.mem_of_getElem? (i := 12) rfl) (by decide) (by decide) rfl rfl (V (by decide) (by decide))
    · exact E (r := 15) (c := 1) rfl (List.mem_of_getElem? (i := 12) rfl) (by decide) (by decide) rfl rfl (ten)
    · exact E (r := 16) (c := 0) rfl (List.mem_of_getElem? (i := 13) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 16) (c := 1) rfl (List.mem_of_getElem? (i := 13) rfl) (by decide) (by decide) rfl rfl (rfl)
    · exact E (r := 16) (c := 2) rfl (List.mem_of_getElem? (i := 13) rfl) (by decide) (by decide) rfl rfl (rfl)
    · exact E (r := 17) (c := 0) rfl (List.mem_of_getElem? (i := 14) rfl) (by decide) (by decide) rfl rfl (V' (by decide) (by decide) rfl)
    · exact E (r := 17) (c := 1) rfl (List.mem_of_getElem? (i := 14) rfl) (by decide) (by decide) rfl rfl (V (by decide) (by decide))
    · exact E (r := 18) (c := 0) rfl (List.mem_of_getElem? (i := 15) rfl) (by decide) (by decide) rfl rfl (V (by decide) (by decide))
  · obtain ⟨h1, h2, v, hv, h3, h4⟩ := cstW_ok w hw
    obtain ⟨c, hc⟩ : ∃ c, w.r = 19 + c + 1 := ⟨w.r - 20, by omega⟩
    have hc' : w.r - 20 = c := by omega
    rw [hc'] at h3 h4
    have hl : c < 13 := by omega
    obtain ⟨g1, g2⟩ := cst_get c hl
    obtain ⟨g3, -⟩ := cstL_ok _ (List.mem_of_getElem? g1)
    intro i hi
    rw [hc, base_ro (k := k) hB g2, hv]
    have e : g (80 + c) = cA c := by
      rw [hg _ (by omega) (by omega)]
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    show x.m0.dmem.get? (g (80 + c) + _) = some (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 v) i)
    rw [e, ← h4 i hi, List.getD_eq_getElem _ _ (by omega : w.off + i < _)]
    exact (T.inm.regs _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun c : Label × List UInt8 × Nat ↦ (addrOf c.1, c.2.1)) g3))).2 _ _

end

end

end ProverX64V3Clmul.Whir.Project.Body
