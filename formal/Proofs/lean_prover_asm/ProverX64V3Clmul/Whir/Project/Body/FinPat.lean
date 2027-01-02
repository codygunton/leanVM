module

public import ProverX64V3Clmul.Whir.Project.Body.FinKit
public import ProverX64V3Clmul.Whir.Project.Body.FinChecks
import all ProverX64V3Clmul.Whir.Project.Body.FinWalks
import all ProverX64V3Clmul.Whir.Project.Body.FinChecks

/-!
# The closure of `Terms::project`: the finish up to a claim's sum

- `AtPat`: before pattern `p`. `AtCl`: at claim `i` of pattern `p`, the row `R`. `AtRg`: the claim and its range are known. `AtDn`: the claim's sum before the reduction, after the eights.
- `head`: from the row to the first pattern. `pat_step`, `cl_next`: to a pattern's first claim, and from a claim to the next one, the next pattern, or the ring (`Next`).
-/

namespace ProverX64V3Clmul.Whir.Project.Body.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection)

@[expose] public section

/-- An edge keeps the ghosts below `93` and those of `L`. -/
def keepsG (L : List Nat) (σ : List (Nat × Sym)) : Bool := σ.all fun p ↦ Nat.ble 93 p.1 && !L.contains p.1

/-- Claim `i` of pattern `p`. -/
def clm (y : Project.Lay) (p i : Nat) : Nat := (y.pat p).claims.getD i 0

section
variable [Kraken.Labels] (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (Q : Projection)

/-- The numbers that the code found before the loop. -/
structure Kp (g : Nat → BitVec 64) : Prop where
  v93 : (g 93).toNat = nB y
  v94 : g 94 = BitVec.ofNat 64 (y.T.laneVars - 10)
  v195 : (g 195).toNat = y.P

/-- **Before pattern `p`.** -/
structure AtPat (p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  f : AtF y t o b Q (rowP y Q p) g d
  kp : Kp y g
  hp : p < y.P
  v196 : (g 196).toNat = p

/-- Its vector of claims is known. -/
structure AtPatR (p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  at_ : AtPat y t o b Q p g d
  v199 : g 199 = y.pp + BitVec.ofNat 64 (120 * p + 32)
  v197 : g 197 = y.cps p
  v198 : g 198 = BitVec.ofNat 64 (y.pat p).claims.length

/-- **At claim `i` of pattern `p`**, the row `R`. -/
structure AtCl (p i : Nat) (R : Array E) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  f : AtF y t o b Q R g d
  kp : Kp y g
  hp : p < y.P
  v196 : (g 196).toNat = p
  hi : i < (y.pat p).claims.length
  v201 : g 201 = y.cps p + BitVec.ofNat 64 (8 * i)
  v95 : g 95 = y.cps p + BitVec.ofNat 64 (8 * (y.pat p).claims.length)
  v200 : g 200 = b.q + BitVec.ofNat 64 (24 * (p * len y t))

/-- The claim and its range are known. -/
structure AtRn (p i : Nat) (R : Array E) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cl : AtCl y t o b Q p i R g d
  v96 : g 96 = BitVec.ofNat 64 (clm y p i)
  v97 : g 97 = y.rgp + BitVec.ofNat 64 (16 * clm y p i)
  v98 : g 98 = BitVec.ofNat 64 (y.T.ranges.getD (clm y p i) (0, 0)).1
  v99 : g 99 = BitVec.ofNat 64 (y.T.ranges.getD (clm y p i) (0, 0)).2

/-- The claim's number of products, its entries' places. -/
def nM (c : Nat) : Nat := cHi y Q c - cLo y Q c
def gA (c : Nat) : Nat := c * nB y + cLo y Q c
def qA (p c : Nat) : Nat := p * len y t + (cLo y Q c - lo y t)

/-- **The claim's sum before the reduction**, after `n` products. -/
structure AtDn (p i n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cl : AtCl y t o b Q p i (rowC y Q p i) g d
  v96 : g 96 = BitVec.ofNat 64 (clm y p i)
  lt : cLo y Q (clm y p i) < cHi y Q (clm y p i)
  v160 : g 160 = y.gp + BitVec.ofNat 64 (24 * gA y Q (clm y p i))
  v161 : g 161 = b.q + BitVec.ofNat 64 (24 * qA y t Q p (clm y p i))
  v164 : (g 164).toNat = nM y Q (clm y p i)
  v165 : (g 165).toNat = nM y Q (clm y p i)
  acc : ∀ j < 6, g (148 + j) = acW (cF y Q (clm y p i)) (cG y Q p (clm y p i)) n j

/-- **Before turn `k`** of eight products. -/
structure AtEi (p i k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  dn : AtDn y t o b Q p i (8 * k) g d
  hk : k < nM y Q (clm y p i) / 8
  v162 : (g 162).toNat = k
  v163 : (g 163).toNat = nM y Q (clm y p i) / 8 - k

end

section
variable [Host] (x : Fx) (k : Nat) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (Q : Projection)

/-- **After pattern `p`**: the next one, or the ring. -/
def Next (p : Nat) (st : MachineState) : Prop :=
  (∃ g, HAt x k c4163p (six y t b) (AtPat y t o b Q (p + 1)) g st) ∨ p + 1 = y.P ∧ ∃ g, HAt x k c4528 (six y t b) (AtF y t o b Q (rowP y Q y.P)) g st

end

/-- What the code needs of the terms, besides `Nums`. -/
structure Sh (y : Project.Lay) (t : Nat) (Q : Projection) : Prop where
  start : Q.start = lo y t
  len : Q.len = Body.len y t
  gam : y.T.gamma.size = y.T.ranges.length * nB y
  clm : ∀ p < y.P, ∀ c ∈ (y.pat p).claims, c < y.T.ranges.length
  qs : Q.q.size = y.P * Body.len y t

end

public section

section
variable {σ : List (Nat × Sym)} {E : Env} {L : List Nat}

theorem keepsG_out [Kraken.Labels] (h : keepsG L σ = true) {j : Nat} (hj : j < 93 ∨ j ∈ L) : gOf σ E j = E.vars j := by
  simp only [keepsG, List.all_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  refine gOf_out fun p hp e ↦ ?_
  obtain ⟨h1, h2⟩ := h p hp
  rw [e] at h1 h2
  exact hj.elim (fun h ↦ by omega) h2

end

section
variable [Kraken.Labels] {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {Q : Projection} {p i n : Nat} {R R' : Array E} {g g' : Nat → BitVec 64} {d d' : MachineData}

omit [Kraken.Labels] in
theorem Kp.to (H : Kp y g) (hg : ∀ j ∈ [93, 94, 195], g' j = g j) : Kp y g' :=
  ⟨by rw [hg _ (by simp)]; exact H.v93, by rw [hg _ (by simp)]; exact H.v94, by rw [hg _ (by simp)]; exact H.v195⟩

theorem AtCl.to (H : AtCl y t o b Q p i R g d) (hg : ∀ j ∈ [93, 94, 195, 196, 201, 95, 200], g' j = g j) (hf : AtF y t o b Q R' g' d') : AtCl y t o b Q p i R' g' d' :=
  ⟨hf, H.kp.to fun j hj ↦ hg j (by revert hj; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), H.hp, by rw [hg _ (by simp)]; exact H.v196, H.hi, by rw [hg _ (by simp)]; exact H.v201,
    by rw [hg _ (by simp)]; exact H.v95, by rw [hg _ (by simp)]; exact H.v200⟩

theorem AtDn.to (H : AtDn y t o b Q p i n g d) (hg : ∀ j ∈ [93, 94, 195, 196, 201, 95, 200, 96, 160, 161, 164, 165], g' j = g j) (hf : AtF y t o b Q (rowC y Q p i) g' d') {m : Nat}
    (ha : ∀ j < 6, g' (148 + j) = acW (cF y Q (clm y p i)) (cG y Q p (clm y p i)) m j) : AtDn y t o b Q p i m g' d' :=
  ⟨H.cl.to (fun j hj ↦ hg j (by revert hj; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) hf, by rw [hg _ (by simp)]; exact H.v96, H.lt, by rw [hg _ (by simp)]; exact H.v160,
    by rw [hg _ (by simp)]; exact H.v161, by rw [hg _ (by simp)]; exact H.v164, by rw [hg _ (by simp)]; exact H.v165, ha⟩

end

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {Q : Projection} {p i : Nat} {R : Array E} {g : Nat → BitVec 64} {st st' : MachineState}

/-- A step that writes the frame alone. -/
theorem AtF.calm {g' : Nat → BitVec 64} {d d' : MachineData} (H : AtF y t o b Q R g d) (hg : ∀ j, 18 ≤ j → j < 93 → g' j = g j) {A : Cut2} {e : Nat → BitVec 64} {d0 : MachineData}
    (hs : Same x (six y t b) d.dmem d'.dmem (InLim (A.envAt k e d0) [])) : AtF y t o b Q R g' d' := H.to hg hs fun _ hq ↦ absurd hq lim_none

theorem Sh.of (T : Tk x k kf ka kd y t o) {d : DataMem} (h : Pj y t b Q d) : Sh y t Q := by
  obtain ⟨nL, hS⟩ := T.sh
  exact ⟨h.start, h.len, hS.gamma, fun p hp c hc ↦ (hS.pat p hp).2.2 c hc, h.qs⟩

/-- The cuts without regions. -/
theorem gd0 (T : Tk x k kf ka kd y t o) {W : List Write} {B : Cut2} (hs : Walk.Shape { L0 with words := W } [] [] [] B) (ha : B.aliases = jobA) {F : (Nat → BitVec 64) → MachineData → Prop}
    (h : ∀ g d, F g d → Gh y t o b g) {new : List (BitVec 64 × Nat)} : Good x k B new F := T.good0 hs ha fun g d H ↦ ⟨b, h g d H⟩

omit [Host] in
theorem ofN {v : BitVec 64} {n : Nat} (h : v.toNat = n) : v = BitVec.ofNat 64 n := by rw [← h, ofNat_toNat]

omit [Host] in
/-- The choice of two equal numbers. -/
theorem nv_same [Kraken.Labels] {E : Env} {c : SBool} {a b : Sym} {n : Nat} (ha : nv E a = n) (hb : nv E b = n) : nv E (.ite c a b) = n := by
  unfold nv; split <;> assumption

omit [Host] in
/-- The test of a number against itself. -/
theorem ok_zero [Kraken.Labels] {E : Env} {a : Sym} {n : Nat} (ha : ok E a) (h : nv E a = n) (hn : n < 2 ^ 64) : okB E (.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)) := by
  unfold okB; exact ⟨by unfold ok; exact ⟨ha, ha⟩, by unfold ok; trivial, by unfold nv; rw [h, Nat.and_self]; exact ⟨hn, by decide⟩⟩
omit [Host] in
theorem zero_iff [Kraken.Labels] {E : Env} {a : Sym} {n : Nat} (h : nv E a = n) : nbP E (.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)) ↔ n = 0 := by
  unfold nbP nv; rw [h, Nat.and_self]
omit [Host] in
theorem zero_of [Kraken.Labels] {E : Env} {a : Sym} {n : Nat} (hc : nbP E (.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0))) (h : nv E a = n) : n = 0 := (zero_iff h).1 hc

/-! ## From the row to the first pattern -/

theorem shl94 (h1 : 10 ≤ y.T.laneVars) (h2 : y.T.laneVars < 64) {g : Nat → BitVec 64} (h52 : g 52 = BitVec.ofNat 64 y.T.laneVars) {A : Cut2} {d : MachineData} :
    (rv E4134.S1 .rdx).eval (A.envAt k g d) = BitVec.ofNat 64 (2 ^ (y.T.laneVars - 10)) ∧ (wat E4134.S1 0 184).eval (A.envAt k g d) = BitVec.ofNat 64 (y.T.laneVars - 10) := by
  have e1 : wat E4134.S1 0 184 = .bin .and .W32 (.bin .sub .W32 (.un (.bytes 0 4) .W64 (.var 52)) (.lit 10)) (.lit 63) := by decide +kernel
  have e2 : rv E4134.S1 .rdx = .bin .shl .W64 (.lit 1) (.bin .and .W32 (.bin .sub .W32 (.un (.bytes 0 4) .W64 (.var 52)) (.lit 10)) (.lit 63)) := by decide +kernel
  have key : ∀ n : Nat, 10 ≤ n → n < 64 → BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 (n - 10) ∧
      BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (n - 10)) = BitVec.ofNat 64 (2 ^ (n - 10)) := by decide +kernel
  rw [e1, e2]
  simp only [Sym.eval, env_vars, h52]
  obtain ⟨k1, k2⟩ := key _ h1 h2
  rw [k1]; exact ⟨k2, rfl⟩

omit [Host] in
theorem v4134 : wat E4134.S1 0 152 = .ite (.cmp .ult .W64 (.var 112) (.var 31)) (.var 112) (.var 31) := by decide +kernel

omit [Host] in
theorem w4133 : ((cE true).regs.all fun q ↦ !(Nat.beq q.1.idx 0) || decide (q = (.rax, .un .trunc .W32 (.var 65)))) = true := by decide +kernel

/-- **From the row to the first pattern.** -/
theorem head (T : Tk x k kf ka kd y t o) (h : HAt x k c4114 (six y t b) (AtRow y t o b Q) g st) :
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4163p (six y t b) (AtPat y t o b Q 0) g' st') st := by
  have n := T.nums
  have v := h.p.gh.nv n
  have hP0 := n.P0
  have h1 := n.lohi
  have h2 := n.hiB
  have hPB := n.PB
  have hlen : 0 < len y t := by unfold len; omega
  have hlB : len y t ≤ nB y := by unfold len; omega
  have hB : nB y ≤ nB y * y.P := Nat.le_mul_of_pos_right _ n.P0
  have hPl : y.P * len y t ≤ nB y * y.P := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hlB
  obtain ⟨nL, hSh⟩ := T.sh
  have v62 := v.v62
  have v63 := v.v63
  have v64 := v.v64
  have v65 := v.v65
  have v31 := v.v31
  have f0 : ∀ g d, AtRow y t o b Q g d → AtF y t o b Q (rowP y Q 0) g d := fun g d h ↦ ⟨h.gh, h.pj, rowP_size 0, h.row.congr fun i _ ↦ by rw [rowP_zero]; exact getD_replicate _ _ _⟩
  -- past the division
  have fin : ∀ g st, HAt x k (cR true) (six y t b) (fun g d ↦ AtF y t o b Q (rowP y Q 0) g d ∧ (g 112).toNat = y.P) g st →
      Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4163p (six y t b) (AtPat y t o b Q 0) g' st') st := fun g st h ↦ by
    have v31 := (h.p.1.gh.nv n).v31
    have v112 := h.p.2
    refine h.walk T.ok T.pc E4134 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ .done _ ⟨_, h.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.f.gh) T.F hl g4134 fun _ hs ↦ ?_⟩, trivial⟩
    · have e := nv_same (c := .cmp .ult .W64 (.var 112) (.var 31)) (E := (cR true).envAt k g st.data) (a := .var 112) (b := .var 31) (by unfold nv; exact v112) (by unfold nv; exact v31)
      have := zero_of (condT hl.2.1.1 (ok_zero (by num_simp; omega) e (by omega))) e
      omega
    · have hk : ∀ j, j < 93 → gOf f4134 ((cR true).envAt k g st.data) j = g j := fun j hj ↦ keepsG_out (L := []) (by decide +kernel) (.inl hj)
      obtain ⟨s1, s2⟩ := shl94 (k := k) hSh.lane.1 hSh.lane.2 (h.p.1.gh 52 (by decide) (by decide)) (A := cR true) (d := st.data)
      have h10 : 2 ^ (y.T.laneVars - 10) = nB y := by show _ = 2 ^ (y.T.laneVars - y.T.lowVars); rw [hSh.low]
      refine ⟨h.p.1.calm (fun j _ hj ↦ hk j hj) hs, ⟨?_, s2, ?_⟩, hP0, rfl⟩
      · show (Sym.eval _ (rv E4134.S1 .rdx)).toNat = _
        rw [s1, h10]; exact ChunkWalk.toNat_ofNat_of (by omega)
      · show (Sym.eval _ (wat E4134.S1 0 152)).toNat = _
        rw [v4134, nv_eval _ (by num_simp; omega), nv_same (a := .var 112) (b := .var 31) (n := y.P) (by unfold nv; exact v112) (by unfold nv; exact v31), BitVec.toNat_ofNat]; omega
  have next : ∀ (c : Bool) g st, (c = true → y.P * len y t < 2 ^ 32 ∧ len y t < 2 ^ 32) → HAt x k (cE c) (six y t b) (AtRow y t o b Q) g st →
      Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4163p (six y t b) (AtPat y t o b Q 0) g' st') st := fun c g st hc h ↦ by
    have hq : y.P * len y t / len y t = y.P := Nat.mul_div_cancel _ hlen
    refine (h.div (i := 112) (j := 111) (N := y.P * len y t) (D := len y t) (a := .var 65) (d := .var 64) (b32 := c) (r := .rcx) (B := cR c) T.ok T.pc (by decide) (by decide) (by decide)
      (by rw [T.F]; exact dvE c) (h.p.gh 65 (by decide) (by decide)) (h.p.gh 64 (by decide) (by decide)) hlen (by omega) (by omega) (fun e ↦ ⟨(hc e).2, (hc e).1⟩)
      (P' := fun g d ↦ AtF y t o b Q (rowP y Q 0) g d ∧ (g 112).toNat = y.P) (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.1.gh) fun d _ hs ↦ ⟨?_, ?_⟩).bindR fun st2 h2 ↦ ?_
    · refine (f0 _ _ h.p).to (fun j h1 h2 ↦ ?_) hs fun _ h ↦ h.elim
      rw [setG_ne (by omega), setG_ne (by omega)]
    · rw [setG_ne (by decide), setG_eq, hq]; exact ChunkWalk.toNat_ofNat_of (by omega)
    · cases c with
      | true => exact fin _ st2 h2
      | false =>
        refine h2.walk T.ok T.pc E4130 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ fin _ st' (h2.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.1.gh) T.F hl g4130 fun _ hs ↦
          ⟨h2.p.1.calm (fun _ _ _ ↦ rfl) hs, h2.p.2⟩), trivial⟩
  have hor : (y.P * len y t) ||| len y t < 2 ^ 64 := Nat.or_lt_two_pow (by omega) (by omega)
  refine h.walk T.ok T.pc E4114 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c; omega
  · have c := condT hl.2.1.1 (by num_simp; rw [v65, v64]; exact ⟨hor, by omega⟩)
    num_at c
    rw [v65, v64] at c
    have h5 : y.P * len y t ≤ (y.P * len y t) ||| len y t := Nat.left_le_or
    have h6 : len y t ≤ (y.P * len y t) ||| len y t := Nat.right_le_or
    have h7 := h.to (B := c4133p) (P' := AtRow y t o b Q) T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.gh) T.F hl g4114t.1 fun _ hs ↦ by
      have := (f0 _ _ h.p).calm (fun _ _ _ ↦ rfl) hs
      exact ⟨this.gh, this.pj, this.row.congr fun i _ ↦ by rw [rowP_zero]; exact (getD_replicate _ _ _).symm⟩
    have gd := gd0 (B := cE true) (new := six y t b) T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl (fun _ _ (h : AtRow y t o b Q _ _) ↦ h.gh) _ _ h7.p h7.hp
    refine next true _ st' (fun _ ↦ by omega) (h7.recut T.ok [0] [] g4114t.2 gd.1 gd.2 (fun q hq hi ↦ ?_) (fun _ _ h ↦ absurd h List.not_mem_nil) h7.p)
    have hq' := List.all_eq_true.mp w4133 q hq
    have : q = (.rax, .un .trunc .W32 (.var 65)) := by simpa [List.mem_singleton.mp hi] using hq'
    subst this
    refine (h7.reg (r := .rax) (v := .var 65) rfl).trans ?_
    show g 65 = UnOp.apply .trunc .W32 (g 65)
    rw [ofN v65]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · refine next false _ st' (fun h ↦ by cases h) (h.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.gh) T.F hl (g4114f) fun _ hs ↦ ?_)
    have := (f0 _ _ h.p).calm (fun _ _ _ ↦ rfl) hs
    exact ⟨this.gh, this.pj, this.row.congr fun i _ ↦ by rw [rowP_zero]; exact (getD_replicate _ _ _).symm⟩

/-! ## A pattern -/

omit [Host] in
theorem w4163 : (c4163.words.all fun w ↦ !(Nat.beq w.r 33) || (w == ⟨33, 0, 8, .var 197⟩ || w == ⟨33, 8, 8, .var 198⟩)) = true ∧
    openOk c4163p c4163 [199, 197, 198] [(33, 0), (33, 8)] = true := by decide +kernel

/-- **The pattern's vector of claims.** -/
theorem pat_open (T : Tk x k kf ka kd y t o) (H : HAt x k c4163p (six y t b) (AtPat y t o b Q p) g st) : ∃ g', HAt x k c4163 (six y t b) (AtPatR y t o b Q p) g' st := by
  have hp := H.p.hp
  obtain ⟨i1, w1, w2, -⟩ := Tk.clmW T hp
  refine H.opens T.ok [199, 197, 198] [(33, 0), (33, 8)] (fun j ↦ if j = 199 then y.pp + BitVec.ofNat 64 (120 * p + 32) else if j = 197 then y.cps p else BitVec.ofNat 64 (y.pat p).claims.length) w4163.2
    (T.good (W := []) (rd := [(199, 16)]) (ow := []) (al := [(patP, 33, -32)]) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun g d _ A ↦ ⟨A.at_.f.gh, fun q hq ↦ ?_, by simp, List.Pairwise.nil, fun q hq ↦ ?_⟩) (fun g' hg ↦ ?_) fun g' hg w hw hx i hi ↦ ?_
  · obtain rfl := List.mem_singleton.mp hq; show In _ (g 199) 16; rw [A.v199]; exact i1
  · obtain rfl := List.mem_singleton.mp hq
    refine ⟨(199, 16), rfl, by decide, ?_⟩
    show BinOp.apply .add .W64 (g 34) (BinOp.apply .mul .W64 (g 196) (BitVec.ofNat 64 120)) = g 199 + BitVec.ofInt 64 (-32)
    rw [A.v199, add64, mul64, A.at_.f.gh 34 (by decide) (by decide), ofN A.at_.v196]
    show y.pp + _ = _
    rw [← BitVec.ofNat_mul, BitVec.ofNat_add, show BitVec.ofInt 64 (-32) = - BitVec.ofNat 64 32 by decide, Nat.mul_comm p]
    bv_omega
  · have A := H.p
    have k0 : ∀ j, j ∉ [199, 197, 198] → g' j = g j := fun j hj ↦ by rw [hg, ite_eq_right hj]
    refine ⟨⟨⟨fun j h1 h2 ↦ (k0 j (by simp; omega)).trans (A.f.gh j h1 h2), A.f.pj, A.f.sz, A.f.row⟩, A.kp.to fun j hj ↦ k0 j (by revert hj; simp; omega), hp, by rw [k0 _ (by simp)]; exact A.v196⟩, ?_, ?_, ?_⟩ <;>
      rw [hg] <;> simp
  · have hw' := List.all_eq_true.mp w4163.1 w hw
    have h33 : w.r = 33 := by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
    rw [h33] at hw'
    simp only [show Nat.beq 33 33 = true from rfl, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hw'
    have e0 : (c4163.envAt k g' st.data).base 33 = y.pp + BitVec.ofNat 64 (120 * p + 32) := (rs_base (p := (199, 16)) rfl).trans (by show g' 199 = _; rw [hg]; simp)
    rcases hw' with rfl | rfl
    · have := (Hp.readW H.hp T.ok i1 (i := 0) (by decide) (by rw [show y.pp + BitVec.ofNat 64 (120 * p + 32) + BitVec.ofNat 64 0 = y.pp + BitVec.ofNat 64 (120 * p + 32) from BitVec.add_zero _]; exact w1)).get hi
      show st.data.dmem.get? ((c4163.envAt k g' st.data).base 33 + _) = some (NativeRustcX64.Sym.byteOf (g' 197) i)
      rw [e0, this, hg]; simp
    · have := (Hp.readW H.hp T.ok i1 (i := 8) (by decide) w2).get hi
      show st.data.dmem.get? ((c4163.envAt k g' st.data).base 33 + _) = some (NativeRustcX64.Sym.byteOf (g' 198) i)
      rw [e0, this, hg]; simp

end

end ProverX64V3Clmul.Whir.Project.Body.Fin
