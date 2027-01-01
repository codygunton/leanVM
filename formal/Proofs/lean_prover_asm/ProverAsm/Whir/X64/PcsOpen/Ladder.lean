module

public import ProverAsm.Whir.X64.PcsOpen.Grow
public import ProverAsm.Whir.X64.PcsOpen.Table
import all ProverAsm.Whir.X64.PcsOpen.Edges

/-!
# `pcs::open`: the ladder

From cut 45 to cut 123: two calls of `malloc`, two or four calls of `grow_one`, and the rates and the folds of
`Whir.ladderShape μ ρ` in two blocks (`Q123`). The walks unroll the loop: the ladder has 3 to 6 levels, by `μ`
(`lad3` to `lad6`). A failed allocation is the only stop.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters
open ProverX64V3Clmul.Whir.PcsOpen (code)

set_option Elab.async false

@[expose] public section

/-! ## Arithmetic -/

/-- `-((μ - 12) >> 2)`, the loop's counter. -/
def negq (x : BitVec 64) : BitVec 64 :=
  UnOp.neg.apply .W64 (BinOp.shr.apply .W64 (BinOp.add.apply .W64 x (BitVec.ofNat 64 18446744073709551604))
    (BitVec.ofNat 64 2))

/-- The loop's test after level `n - 1`. -/
def lastAt (x : BitVec 64) (n : Nat) : Bool :=
  CmpOp.eq.apply .W64 (BinOp.add.apply .W64 x (BitVec.ofNat 64 n)) (BitVec.ofNat 64 3)

/-- The next level's rate: `x + 4 - 1`. -/
def nx (v : Sym) : Sym := .bin .sub .W64 (.bin .add .W64 (.lit 4) v) (.lit 1)

theorem nx_eval [Kraken.Labels] {env : Env} {v : Sym} {n : Nat} (h : v.eval env = BitVec.ofNat 64 n) :
    (nx v).eval env = BitVec.ofNat 64 (n + 3) := by
  show BinOp.sub.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 4) (v.eval env)) (BitVec.ofNat 64 1) = _
  rw [h, add64]
  show ext .W64 (low .W64 _ - low .W64 _) = _
  rw [ext64, low64, low64, ← BitVec.ofNat_add, show 4 + n = n + 3 + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem lad3 : ∀ i : Fin 15, ∀ j : Fin 4, lastAt (negq (BitVec.ofNat 64 (16 + i.val))) 4 = true →
    Whir.ladderShape (16 + i.val) (1 + j.val) = [(6, 1 + j.val), (4, 1 + j.val + 3), (4, 1 + j.val + 6)] := by
  decide +kernel

theorem lad4 : ∀ i : Fin 15, ∀ j : Fin 4, lastAt (negq (BitVec.ofNat 64 (16 + i.val))) 5 = true →
    Whir.ladderShape (16 + i.val) (1 + j.val) =
      [(6, 1 + j.val), (4, 1 + j.val + 3), (4, 1 + j.val + 6), (4, 1 + j.val + 9)] := by
  decide +kernel

theorem lad5 : ∀ i : Fin 15, ∀ j : Fin 4, lastAt (negq (BitVec.ofNat 64 (16 + i.val))) 6 = true →
    Whir.ladderShape (16 + i.val) (1 + j.val) =
      [(6, 1 + j.val), (4, 1 + j.val + 3), (4, 1 + j.val + 6), (4, 1 + j.val + 9), (4, 1 + j.val + 12)] := by
  decide +kernel

theorem lad6 : ∀ i : Fin 15, ∀ j : Fin 4, lastAt (negq (BitVec.ofNat 64 (16 + i.val))) 7 = true →
    Whir.ladderShape (16 + i.val) (1 + j.val) =
      [(6, 1 + j.val), (4, 1 + j.val + 3), (4, 1 + j.val + 6), (4, 1 + j.val + 9), (4, 1 + j.val + 12),
        (4, 1 + j.val + 15)] := by
  decide +kernel

/-- The ladder has at most six levels. -/
theorem lad_end : ∀ i : Fin 15, lastAt (negq (BitVec.ofNat 64 (16 + i.val))) 8 = false ∧
    lastAt (negq (BitVec.ofNat 64 (16 + i.val))) 9 = false ∧
    (lastAt (negq (BitVec.ofNat 64 (16 + i.val))) 4 = true ∨ lastAt (negq (BitVec.ofNat 64 (16 + i.val))) 5 = true ∨
      lastAt (negq (BitVec.ofNat 64 (16 + i.val))) 6 = true ∨ lastAt (negq (BitVec.ofNat 64 (16 + i.val))) 7 =
          true) := by
  decide +kernel

/-- `testq x, x`. -/
theorem test_zero {x : BitVec 64} {b : Bool}
    (h : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 x x) (BitVec.ofNat 64 0) = b) : b = true ↔ x = 0 := by
  rw [show BinOp.and.apply .W64 x x = x by
    show ext .W64 (low .W64 x &&& low .W64 x) = x
    rw [ext64, low64, BitVec.and_self]] at h
  rw [← h]
  show (low .W64 x == low .W64 _) = true ↔ _
  rw [low64, low64]
  exact beq_iff_eq

section
variable [Host] {rt : Runtime} {S Sg : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k : Nat}
  {Stp : MachineState → Prop} {l : Label}

/-- The heap of the body with the blocks `new`. -/
abbrev Hp (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (new : List (BitVec 64 × Nat)) (d : MachineData) :
    Prop := HeapAt rt S σ0 m0 [] new [] d

omit [Host] in
theorem born6 {A : Cut2} {g : Nat → BitVec 64} {new : List (BitVec 64 × Nat)} (h : A.born = [6]) {x : BitVec 64 × Nat}
    (hr : (A.regions g)[6]? = some x) (hx : x ∈ new) : BornIn A g new := by
  intro r hr' b n hb
  rw [h, List.mem_singleton] at hr'
  subst hr'
  rw [hr, Option.some.injEq] at hb
  subst hb
  exact ⟨_, hx, fun i hi => inRange_lt hi⟩

omit [Host] in
theorem born67 {A : Cut2} {g : Nat → BitVec 64} {new : List (BitVec 64 × Nat)} (h : A.born = [6, 7])
    {x y : BitVec 64 × Nat} (hr : (A.regions g)[6]? = some x) (hs : (A.regions g)[7]? = some y) (hx : x ∈ new)
    (hy : y ∈ new) : BornIn A g new := by
  intro r hr' b n hb
  rw [h] at hr'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl
  · rw [hr, Option.some.injEq] at hb
    subst hb
    exact ⟨_, hx, fun i hi => inRange_lt hi⟩
  · rw [hs, Option.some.injEq] at hb
    subst hb
    exact ⟨_, hy, fun i hi => inRange_lt hi⟩

/-- The heap at a leaf, by its cut's checks. -/
theorem leaf_heap (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : AtC a m0 k A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)} {new : List (BitVec 64 × Nat)}
    (hck : (writesWithin Sy lim && cutOk A && limOk A lim) = true) (hb : BornIn A g new) (hH : Hp rt S σ0 m0 new
        st.data) :
    Hp rt S σ0 m0 new st1.data := by
  simp only [Bool.and_eq_true] at hck
  exact heap_leaf hE hS (fun _ h => no_old h) hA hm hck.1.1 (rangeOk_of hA hck.1.2 hb hck.2) hH fun _ h => by cases h

/-! ## The first two blocks -/

/-- `malloc`'s result `p` for 8 bytes, with the blocks `new` before. -/
def Got8 (k i : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (p : BitVec 64) (new : List (BitVec 64 × Nat))
    (d : MachineData) : Prop :=
  p = 0 ∧ NullAt m0 k i d ∧ Hp rt S σ0 m0 new d ∨ p ≠ 0 ∧ p.toNat % 8 = 0 ∧ Hp rt S σ0 m0 ((p, 8) :: new) d

/-- The facts at 49: the folds' block. -/
def Q49 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop := Cfg a g ∧ (g 25).toNat % 8 = 0 ∧ Hp rt S σ0 m0 [(g 25, 8)] d

/-- The facts at 61: the rates' block too. -/
def Q61 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop := Cfg a g ∧ (g 25).toNat % 8 = 0 ∧ (g 26).toNat % 8 = 0 ∧ Hp rt S σ0 m0 [(g 26, 8), (g 25,
        8)] d

/-- **From 45 to 49.** -/
theorem to_c49 (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hSg : Sg + 336 ≤ S)
    (hE : Entry rt S σ0 a m0) (hStp : Names m0 k Stp) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c45 (Q45 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c49 (Q49 rt S σ0 a m0) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  obtain ⟨hc, hH⟩ := hA.p
  refine Eventually.bind (hA.walk (R := fun st => (∃ g, AtC a m0 k c47 (fun g d => Cfg a g ∧
    Got8 k 47 rt S σ0 m0 (g 25) [] d) g st) ∨ Stp st) hp w45 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩) fun st
        h => ?_
  · have hrdi : reg st1.data .rdi = 8#64 := hm.regs .rdi (.lit 8) rfl
    refine (malloc_call (Stp := Stp) (P' := fun g d => Cfg a g ∧ Got8 k 47 rt S σ0 m0 (g 25) [] d) hmal hStp hSg hE
      (fun _ h => no_old h) hA hm hpc rfl e47 (by decide +kernel)
      (leaf_heap hE hS hA hm (lim := [dR]) (by decide +kernel) (BornIn.nil rfl) hH) (BornIn.nil rfl)
      (by rw [hrdi]; decide) fun d2 h => ⟨fresh2_none (by decide), (fun q hq => by cases hq),
        ⟨hc.mu, hc.rho, hc.arr, hc.cnt⟩, ?_⟩).mono fun _ h => h.imp_left fun h => ⟨_, h⟩
    rw [hrdi] at h
    exact h.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2 3 (by decide) (by decide), h3⟩
  · obtain ⟨g, hA⟩ | h := h
    swap
    · exact .done _ (.inr h)
    obtain ⟨hc, h⟩ := hA.p
    refine ProverAsm.Runtime.At2.walkReach hp hA w47 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ hr => ?_, fun st1 ⟨hm, hcd, hpc⟩ _ => ?_,
        trivial⟩
    · obtain ⟨-, hN, -⟩ | ⟨h0, -⟩ := h
      · exact hStp.stop (by decide) hA.pc hN hr (stop_leaf hp hE hS hA (by decide +kernel) hm hpc e335 w335 (.inl rfl))
      · exact absurd ((test_zero hcd.1).mp rfl) h0
    · obtain ⟨h0, -⟩ | ⟨-, hal, hH⟩ := h
      · exact absurd ((test_zero hcd.1).mpr h0) (by decide)
      have hH1 := leaf_heap (new := [(g 25, 8)]) hE hS hA hm (lim := []) (by decide +kernel) (BornIn.nil rfl) hH
      exact .done _ (.inl ⟨_, next (P' := Q49 rt S σ0 a m0) (B := c49) (σ := []) hE hS hA hm hpc e49 (by decide +kernel)
        (fresh_block (x := (g 25, 8)) hE hS (fun _ h => no_old h) hA (by decide +kernel) (by decide +kernel)
          (fun _ _ => rfl) rfl (by decide) rfl hH1 List.mem_cons_self fun r h1 h2 => by omega) (fun q hq => by cases hq)
        ⟨⟨hc.mu, hc.rho, hc.arr, hc.cnt⟩, hal, hH1⟩⟩)

/-- **From 49 to 61.** -/
theorem to_c61 (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hSg : Sg + 336 ≤ S)
    (hE : Entry rt S σ0 a m0) (hStp : Names m0 k Stp) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c49 (Q49 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c61 (Q61 rt S σ0 a m0) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  obtain ⟨hc, hal5, hH⟩ := hA.p
  refine Eventually.bind (hA.walk (R := fun st => (∃ g, AtC a m0 k c59 (fun g d => Cfg a g ∧ (g 25).toNat % 8 = 0 ∧
    Got8 k 59 rt S σ0 m0 (g 26) [(g 25, 8)] d) g st) ∨ Stp st) hp w49 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩)
    fun st h => ?_
  · have hrdi : reg st1.data .rdi = 8#64 := hm.regs .rdi (.lit 8) rfl
    have hb : BornIn c49 g [(g 25, 8)] := born6 rfl rfl List.mem_cons_self
    refine (malloc_call (Stp := Stp) (P' := fun g d => Cfg a g ∧ (g 25).toNat % 8 = 0 ∧
      Got8 k 59 rt S σ0 m0 (g 26) [(g 25, 8)] d) hmal hStp hSg hE (fun _ h => no_old h) hA hm hpc rfl e59 (by decide +kernel)
      (leaf_heap hE hS hA hm (lim := [dF, (6, 0, 8)]) (by decide +kernel) hb hH) hb
      (by rw [hrdi]; decide) fun d2 h => ⟨fresh2_none (by decide), (fun q hq => by cases hq),
        ⟨hc.mu, hc.rho, hc.arr, hc.cnt⟩, hal5, ?_⟩).mono fun _ h => h.imp_left fun h => ⟨_, h⟩
    rw [hrdi] at h
    exact h.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2 3 (by decide) (by decide), h3⟩
  · obtain ⟨g, hA⟩ | h := h
    swap
    · exact .done _ (.inr h)
    obtain ⟨hc, hal5, h⟩ := hA.p
    refine ProverAsm.Runtime.At2.walkReach hp hA w59 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ hr => ?_, fun st1 ⟨hm, hcd, hpc⟩ _ => ?_,
        trivial⟩
    · obtain ⟨-, hN, -⟩ | ⟨h0, -⟩ := h
      · exact hStp.stop (by decide) hA.pc hN hr (stop_leaf hp hE hS hA (by decide +kernel) hm hpc e341 w341 (.inl rfl))
      · exact absurd ((test_zero hcd.1).mp rfl) h0
    · obtain ⟨h0, -⟩ | ⟨-, hal, hH⟩ := h
      · exact absurd ((test_zero hcd.1).mpr h0) (by decide)
      have hH1 := leaf_heap (new := [(g 26, 8), (g 25, 8)]) hE hS hA hm (lim := []) (by decide +kernel)
        (born6 rfl rfl (List.mem_cons_of_mem _ List.mem_cons_self)) hH
      exact .done _ (.inl ⟨_, next (P' := Q61 rt S σ0 a m0) (B := c61) (σ := []) hE hS hA hm hpc e61 (by decide +kernel)
        (fresh_block (x := (g 26, 8)) hE hS (fun _ h => no_old h) hA (by decide +kernel) (by decide +kernel)
          (fun _ _ => rfl) rfl (by decide) rfl hH1 List.mem_cons_self fun r h1 h2 y hy => by
            obtain rfl : r = 6 := by omega
            obtain rfl := Option.some.inj hy
            exact (List.pairwise_cons.mp hH1.2.2).1 _ List.mem_cons_self) (fun q hq => by cases hq)
        ⟨⟨hc.mu, hc.rho, hc.arr, hc.cnt⟩, hal5, hal, hH1⟩⟩)

/-! ## The levels -/

/-- The facts at 73: the rates' new block. -/
def Q73 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Cfg a g ∧ (g 28).toNat % 8 = 0 ∧ Hp rt S σ0 m0 [(g 28, 32), (g 25, 8)] d

/-- The facts at 83: the folds' new block. -/
def Q83 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Cfg a g ∧ g 35 = BitVec.ofNat 64 (a.ρ + 3) ∧ (g 28).toNat % 8 = 0 ∧ (g 30).toNat % 8 = 0 ∧
    Hp rt S σ0 m0 [(g 30, 32), (g 28, 32)] d

/-- The ghosts of the fifth level. -/
def Lv5 (a : PcsOpenArgs) (g : Nat → BitVec 64) : Prop :=
  Cfg a g ∧ g 35 = BitVec.ofNat 64 (a.ρ + 3) ∧ g 36 = BitVec.ofNat 64 (a.ρ + 6) ∧ g 34 = BitVec.ofNat 64 (a.ρ + 9) ∧
    g 33 = negq (BitVec.ofNat 64 a.μ) ∧ lastAt (g 33) 4 = false ∧ lastAt (g 33) 5 = false

/-- The facts at 112: the rates' third block. -/
def Q112 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Lv5 a g ∧ (g 32).toNat % 8 = 0 ∧ Hp rt S σ0 m0 [(g 32, 64), (g 30, 32)] d

/-- The facts at 122: the folds' third block. -/
def Q122 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Lv5 a g ∧ g 37 = BitVec.ofNat 64 (a.ρ + 12) ∧ (g 32).toNat % 8 = 0 ∧ (g 38).toNat % 8 = 0 ∧
    Hp rt S σ0 m0 [(g 38, 64), (g 32, 64)] d

theorem rho_lt (hE : Entry rt S σ0 a m0) : a.ρ ≤ 4 := by
  obtain ⟨-, j, -, h⟩ := admissible_iff.mp hE.adm
  have := j.isLt
  omega

/-- **From 61 to 73.** -/
theorem to_c73 (hp : NativeRustcX64.Placed code k) (hgrow : GrowOnce ProverX64V3Clmul.Runtime.AllocAbort rt Sg l) (hStp : Names m0 k Stp) (hl : l = growLabel)
    (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c61 (Q61 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k (c73 (.lit 4) [.var 22]) (Q73 rt S σ0 a m0) g st) ∨ Stp st)
      st := by
  subst hl
  have hS : 336 ≤ S := by omega
  obtain ⟨hc, hal5, hal6, hH⟩ := hA.p
  have hr4 := rho_lt hE
  refine hA.walk hp w61 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb : BornIn c61 g [(g 26, 8), (g 25, 8)] :=
    born67 rfl rfl rfl (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have e27 : gOf σ72 (c61.envAt k g st.data) 27 = g 26 := BitVec.add_zero _
  have hus : Us st1.data.dmem (g 26) [a.ρ] := us_at (vs := [.var 22]) hm (r := 7) (n := 8) rfl (by decide)
    (by decide +kernel) (congrArg₂ List.cons hc.rho rfl) (by simp; omega)
  refine (grow_step hgrow hStp rfl hSg hE hA hm hpc (o := 88) (c := 1) (ky := 25) (ny := 8) (jc := 29) (jp := 28) (jv := 27)
    (ws := [a.ρ]) (D := d72) (Bc := b73) (Bn := n73) (by decide +kernel) e72 (by decide +kernel) e73 (by decide +kernel)
        f73
    (by rw [e27]; exact leaf_heap hE hS hA hm (lim := [dF, (7, 0, 8)]) (by decide +kernel) hb hH)
    (by rw [e27]; exact hus) (Nat.le_refl 1)).mono fun st2 h => h.imp_left fun ⟨g', hB⟩ => ⟨g', ?_⟩
  obtain ⟨hg, hcap, hal, hH2, hu⟩ := hB.p
  have c1 : Cfg a g' := ⟨(hg 21 (by decide) (by decide)).trans hc.mu, (hg 22 (by decide) (by decide)).trans hc.rho,
    (hg 23 (by decide) (by decide)).trans hc.arr, (hg 24 (by decide) (by decide)).trans hc.cnt⟩
  exact reword hB (j := 29) (n := 4) hcap (r := 7) (b := g' 28) (m := 32) rfl (vs := [.var 22]) (ws := [a.ρ])
    (congrArg₂ List.cons c1.rho rfl) hu rfl (by decide +kernel) ⟨c1, hal, hH2⟩

/-- **From 73 to 83.** -/
theorem to_c83 (hp : NativeRustcX64.Placed code k) (hgrow : GrowOnce ProverX64V3Clmul.Runtime.AllocAbort rt Sg l) (hStp : Names m0 k Stp) (hl : l = growLabel)
    (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k (c73 (.lit 4) [.var 22]) (Q73 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k (c83 (.lit 4) [.lit 6]) (Q83 rt S σ0 a m0) g st) ∨ Stp st)
      st := by
  subst hl
  have hS : 336 ≤ S := by omega
  obtain ⟨hc, hal8, hH⟩ := hA.p
  refine hA.walk hp w73 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb : BornIn (c73 (.lit 4) [.var 22]) g [(g 28, 32), (g 25, 8)] :=
    born67 rfl rfl rfl (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have e31 : gOf σ82 ((c73 (.lit 4) [.var 22]).envAt k g st.data) 31 = g 25 := BitVec.add_zero _
  have e35 : gOf σ82 ((c73 (.lit 4) [.var 22]).envAt k g st.data) 35 = BitVec.ofNat 64 (a.ρ + 3) := by
    show (mkAdd64 (.var 22) (.lit 3)).eval _ = _
    rw [eval_mkAdd64, BitVec.ofNat_add, ← hc.rho]
    rfl
  have hus : Us st1.data.dmem (g 25) [6] := us_at (vs := [.lit 6]) hm (r := 6) (n := 8) rfl (by decide)
    (by decide +kernel) rfl (by decide)
  refine (grow_step hgrow hStp rfl hSg hE hA hm hpc (o := 24) (c := 1) (ky := 28) (ny := 32) (jc := 29) (jp := 30) (jv := 31)
    (ws := [6]) (D := d82) (Bc := b83) (Bn := n83) (by decide +kernel) e82 (by decide +kernel) e83 (by decide +kernel)
        f83
    (by rw [e31]; exact (leaf_heap hE hS hA hm (lim := [dF, (7, 0, 32)]) (by decide +kernel) hb hH).swap)
    (by rw [e31]; exact hus) (by decide)).mono fun st2 h => h.imp_left fun ⟨g', hB⟩ => ⟨g', ?_⟩
  obtain ⟨hg, hcap, hal, hH2, hu⟩ := hB.p
  have c1 : Cfg a g' := ⟨(hg 21 (by decide) (by decide)).trans hc.mu, (hg 22 (by decide) (by decide)).trans hc.rho,
    (hg 23 (by decide) (by decide)).trans hc.arr, (hg 24 (by decide) (by decide)).trans hc.cnt⟩
  have h28 : g' 28 = g 28 := hg 28 (by decide) (by decide)
  exact reword hB (j := 29) (n := 4) hcap (r := 7) (b := g' 30) (m := 32) rfl (vs := [.lit 6]) (ws := [6])
    rfl hu rfl (by decide +kernel) ⟨c1, (hg 35 (by decide) (by decide)).trans e35, by rw [h28]; exact hal8, hal, hH2⟩

/-- The facts at 123: `n` levels in two blocks of `c` words, the rates at `g 40` and the folds at `g 41`. -/
def Q123 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  let sh := Whir.ladderShape a.μ a.ρ
  Cfg a g ∧ (g 40).toNat % 8 = 0 ∧ (g 41).toNat % 8 = 0 ∧ g 42 = BitVec.ofNat 64 sh.length ∧
    ∃ c, 0 < c ∧ c ≤ 8 ∧ sh.length ≤ c ∧ g 43 = BitVec.ofNat 64 c ∧ g 44 = BitVec.ofNat 64 c ∧
      HeapAt rt S σ0 m0 [] [(g 40, 8 * c), (g 41, 8 * c)]
        [(g 40, wordsLE (sh.map (·.2))), (g 41, wordsLE (sh.map (·.1)))] d

/-- **A leaf at the ladder's end**: `n` levels, the rates `vr` in region 6 and the folds `vf` in region 7. -/
theorem ladder_end (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : AtC a m0 k A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + 123)) {n c jr jf : Nat} {vr vf :
        List Sym}
    (hrs : A.rs = baseRs ++ [(jr, 8 * c), (jf, 8 * c)]) (hbn : A.born = [6, 7])
    (hok : edgeOk2 (σ123 n c) A c123 6 Sy [dF, (6, 0, 8 * c), (7, 0, 8 * c)] = true)
    (hck : (writesWithin Sy [dF, (6, 0, 8 * c), (7, 0, 8 * c)] && cutOk A && limOk A [dF, (6, 0, 8 * c), (7, 0, 8 * c)]
        &&
      foundAll 6 vr Sy && foundAll 7 vf Sy) = true) (hc : Cfg a g) (hal : (g jr).toNat % 8 = 0 ∧ (g jf).toNat % 8 = 0)
    (h0 : 0 < c) (h8 : c ≤ 8) (hnc : n ≤ c) (hH : Hp rt S σ0 m0 [(g jr, 8 * c), (g jf, 8 * c)] st.data)
    (hn : (Whir.ladderShape a.μ a.ρ).length = n)
    (hr : vr.map (·.eval (A.envAt k g st.data)) = (Whir.ladderShape a.μ a.ρ).map fun q => BitVec.ofNat 64 q.2)
    (hf : vf.map (·.eval (A.envAt k g st.data)) = (Whir.ladderShape a.μ a.ρ).map fun q => BitVec.ofNat 64 q.1)
    (hlt : ∀ q ∈ Whir.ladderShape a.μ a.ρ, q.1 < 2 ^ 64 ∧ q.2 < 2 ^ 64) :
    ∃ g', AtC a m0 k c123 (Q123 rt S σ0 a m0) g' st1 := by
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨⟨⟨hw, hcA⟩, hl⟩, hfr⟩, hff⟩ := hck
  have h6 : (A.envAt k g st.data).regions[6]? = some (g jr, 8 * c) := by
    show (A.regions g)[6]? = _
    rw [Cut.regions_get, hrs]; rfl
  have h7 : (A.envAt k g st.data).regions[7]? = some (g jf, 8 * c) := by
    show (A.regions g)[7]? = _
    rw [Cut.regions_get, hrs]; rfl
  have hlr : vr.length = n := by have := congrArg List.length hr; simpa [hn] using this
  have hlf : vf.length = n := by have := congrArg List.length hf; simpa [hn] using this
  have ur : Us st1.data.dmem (g jr) ((Whir.ladderShape a.μ a.ρ).map (·.2)) :=
    us_at hm h6 (by omega) hfr (by rw [hr, List.map_map]; rfl) fun w hw => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
      exact (hlt q hq).2
  have uf : Us st1.data.dmem (g jf) ((Whir.ladderShape a.μ a.ρ).map (·.1)) :=
    us_at hm h7 (by omega) hff (by rw [hf, List.map_map]; rfl) fun w hw => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
      exact (hlt q hq).1
  have hH1 : HeapAt rt S σ0 m0 [] [(g jr, 8 * c), (g jf, 8 * c)] [(g jr, wordsLE ((Whir.ladderShape a.μ a.ρ).map
      (·.2))),
      (g jf, wordsLE ((Whir.ladderShape a.μ a.ρ).map (·.1)))] st1.data := by
    refine heap_leaf hE hS (fun _ h => no_old h) hA hm hw (rangeOk_of hA hcA
      (born67 hbn h6 h7 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)) hl) hH fun t ht => .inr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨⟨_, List.mem_cons_self, TxtIn.self (g jr, 8 * c) _ (by
        rw [ProverAsm.Bus.X64.Balance.length_wordsLE, List.length_map, hn]; simp only; omega)⟩, us_bytes ur⟩
    · exact ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self, TxtIn.self (g jf, 8 * c) _ (by
        rw [ProverAsm.Bus.X64.Balance.length_wordsLE, List.length_map, hn]; simp only; omega)⟩, us_bytes uf⟩
  have e40 : gOf (σ123 n c) (A.envAt k g st.data) 40 = g jr := by
    show (A.envAt k g st.data).base 6 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h6]
    exact BitVec.add_zero _
  have e41 : gOf (σ123 n c) (A.envAt k g st.data) 41 = g jf := by
    show (A.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h7]
    exact BitVec.add_zero _
  refine ⟨_, next (P' := Q123 rt S σ0 a m0) (B := c123) (σ := σ123 n c) hE hS hA hm hpc hok (by rw [hcA, hl]; rfl)
    (fresh2_none (Nat.le_refl 6)) (fun q hq => by cases hq) ⟨⟨hc.mu, hc.rho, hc.arr, hc.cnt⟩, ?_, ?_, ?_, c, h0, h8, ?_,
        rfl,
      rfl, ?_⟩⟩
  · rw [e40]; exact hal.1
  · rw [e41]; exact hal.2
  · rw [hn]; rfl
  · rw [hn]; exact hnc
  · rw [e40, e41]; exact hH1

/-- **From 83**: to the ladder's end with 3 or 4 levels, or to 112. -/
theorem from_c83 (hp : NativeRustcX64.Placed code k) (hgrow : GrowOnce ProverX64V3Clmul.Runtime.AllocAbort rt Sg l) (hStp : Names m0 k Stp) (hl : l = growLabel)
    (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k (c83 (.lit 4) [.lit 6]) (Q83 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ((∃ g, AtC a m0 k c123 (Q123 rt S σ0 a m0) g st) ∨
      ∃ g, AtC a m0 k (c112 (.lit 8) rates4) (Q112 rt S σ0 a m0) g st) ∨ Stp st) st := by
  subst hl
  have hS : 336 ≤ S := by omega
  obtain ⟨hc, h35, hal8, hal30, hH⟩ := hA.p
  obtain ⟨i, j, hμ, hρ⟩ := admissible_iff.mp hE.adm
  have hr4 := rho_lt hE
  let env := (c83 (.lit 4) [.lit 6]).envAt k g st.data
  have n1 : (nx (.var 35)).eval env = BitVec.ofNat 64 (a.ρ + 6) := nx_eval h35
  have n2 : (nx (nx (.var 35))).eval env = BitVec.ofNat 64 (a.ρ + 9) := nx_eval n1
  have hq : ∀ n, CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (negq (g 21)) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 3) =
      lastAt (negq (BitVec.ofNat 64 (16 + i.val))) n := fun n => by rw [hc.mu, hμ]; rfl
  refine hA.walk hp w83 ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ => .done _ (.inl (.inl ?_)),
    fun st1 ⟨hm, hcd, hpc⟩ => .done _ (.inl (.inl ?_)), fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · have hsh := lad3 i j ((hq 4).symm.trans hcd.1)
    rw [← hμ, ← hρ] at hsh
    refine ladder_end hE hS hA hm hpc (n := 3) (c := 4) (jr := 28) (jf := 30) (vr := [.var 22, .var 35, nx (.var 35)])
      (vf := [.lit 6, .lit 4, .lit 4]) rfl rfl e123a (by decide +kernel) hc ⟨hal8, hal30⟩ (by decide) (by decide) (by
          decide)
      hH.swap (by rw [hsh]; rfl) ?_ (by rw [hsh]; rfl) (by rw [hsh]; simp; omega)
    rw [hsh]
    exact congrArg₂ List.cons hc.rho (congrArg₂ List.cons h35 (congrArg₂ List.cons n1 rfl))
  · have hsh := lad4 i j ((hq 5).symm.trans hcd.1)
    rw [← hμ, ← hρ] at hsh
    refine ladder_end hE hS hA hm hpc (n := 4) (c := 4) (jr := 28) (jf := 30)
      (vr := [.var 22, .var 35, nx (.var 35), nx (nx (.var 35))])
      (vf := [.lit 6, .lit 4, .lit 4, .lit 4]) rfl rfl e123b (by decide +kernel) hc ⟨hal8, hal30⟩ (by decide) (by
          decide)
      (by decide) hH.swap (by rw [hsh]; rfl) ?_ (by rw [hsh]; rfl) (by rw [hsh]; simp; omega)
    rw [hsh]
    exact congrArg₂ List.cons hc.rho (congrArg₂ List.cons h35 (congrArg₂ List.cons n1 (congrArg₂ List.cons n2 rfl)))
  · have l5 := (hq 5).symm.trans hcd.1
    have l4 := (hq 4).symm.trans hcd.2.1
    have hb : BornIn (c83 (.lit 4) [.lit 6]) g [(g 30, 32), (g 28, 32)] :=
      born67 rfl rfl rfl (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    have e39 : gOf σ111 env 39 = g 28 := BitVec.add_zero _
    have e33 : gOf σ111 env 33 = negq (BitVec.ofNat 64 a.μ) := by rw [← hc.mu]; rfl
    have hus : Us st1.data.dmem (g 28) [a.ρ, a.ρ + 3, a.ρ + 6, a.ρ + 9] :=
      us_at (vs := [.var 22, .var 35, nx (.var 35), nx (nx (.var 35))]) hm (r := 6) (n := 32) rfl (by decide)
        (by decide +kernel) (congrArg₂ List.cons hc.rho (congrArg₂ List.cons h35 (congrArg₂ List.cons n1
          (congrArg₂ List.cons n2 rfl)))) (by simp; omega)
    refine (grow_step hgrow hStp rfl hSg hE hA hm hpc (o := 88) (c := 4) (ky := 30) (ny := 32) (jc := 31) (jp := 32) (jv := 39)
      (ws := [a.ρ, a.ρ + 3, a.ρ + 6, a.ρ + 9]) (D := d111) (Bc := b112) (Bn := n112) (by decide +kernel) e111 (by
          decide +kernel) e112 (by decide +kernel) f112
      (by rw [e39]; exact (leaf_heap hE hS hA hm (lim := [dF, (6, 0, 32), (7, 0, 32)]) (by decide +kernel) hb hH).swap)
      (by rw [e39]; exact hus) (by simp)).mono fun st2 h => h.imp_left fun ⟨g', hB⟩ => .inr ⟨g', ?_⟩
    obtain ⟨hg, hcap, hal, hH2, hu⟩ := hB.p
    have c1 : Cfg a g' := ⟨(hg 21 (by decide) (by decide)).trans hc.mu, (hg 22 (by decide) (by decide)).trans hc.rho,
      (hg 23 (by decide) (by decide)).trans hc.arr, (hg 24 (by decide) (by decide)).trans hc.cnt⟩
    have g35 : g' 35 = BitVec.ofNat 64 (a.ρ + 3) := (hg 35 (by decide) (by decide)).trans h35
    have g36 : g' 36 = BitVec.ofNat 64 (a.ρ + 6) := (hg 36 (by decide) (by decide)).trans n1
    have g34 : g' 34 = BitVec.ofNat 64 (a.ρ + 9) := (hg 34 (by decide) (by decide)).trans n2
    have g33 : g' 33 = negq (BitVec.ofNat 64 a.μ) := (hg 33 (by decide) (by decide)).trans e33
    refine reword hB (j := 31) (n := 8) hcap (r := 7) (b := g' 32) (m := 64) rfl (vs := rates4)
      (ws := [a.ρ, a.ρ + 3, a.ρ + 6, a.ρ + 9]) (congrArg₂ List.cons c1.rho (congrArg₂ List.cons g35
        (congrArg₂ List.cons g36 (congrArg₂ List.cons g34 rfl)))) hu rfl (by decide +kernel)
      ⟨⟨c1, g35, g36, g34, g33, ?_, ?_⟩, hal, hH2⟩
    · rw [g33, hμ]; exact l4
    · rw [g33, hμ]; exact l5

/-- **From 112 to 122.** -/
theorem to_c122 (hp : NativeRustcX64.Placed code k) (hgrow : GrowOnce ProverX64V3Clmul.Runtime.AllocAbort rt Sg l) (hStp : Names m0 k Stp) (hl : l = growLabel)
    (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k (c112 (.lit 8) rates4) (Q112 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k (c122 (.lit 8) folds4) (Q122 rt S σ0 a m0) g st) ∨ Stp st)
      st := by
  subst hl
  have hS : 336 ≤ S := by omega
  obtain ⟨⟨hc, h35, h36, h34, h33, l4, l5⟩, hal2, hH⟩ := hA.p
  refine hA.walk hp w112 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb : BornIn (c112 (.lit 8) rates4) g [(g 32, 64), (g 30, 32)] :=
    born67 rfl rfl rfl (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have e31 : gOf σ121 ((c112 (.lit 8) rates4).envAt k g st.data) 31 = g 30 := BitVec.add_zero _
  have e37 : gOf σ121 ((c112 (.lit 8) rates4).envAt k g st.data) 37 = BitVec.ofNat 64 (a.ρ + 12) := nx_eval (v := .var
      34) h34
  have hus : Us st1.data.dmem (g 30) [6, 4, 4, 4] := us_at (vs := folds4) hm (r := 6) (n := 32) rfl (by decide)
    (by decide +kernel) rfl (by decide)
  refine (grow_step hgrow hStp rfl hSg hE hA hm hpc (o := 24) (c := 4) (ky := 32) (ny := 64) (jc := 39) (jp := 38) (jv := 31)
    (ws := [6, 4, 4, 4]) (D := d121) (Bc := b122) (Bn := n122) (by decide +kernel) e121 (by decide +kernel) e122 (by
        decide +kernel) f122
    (by rw [e31]; exact (leaf_heap hE hS hA hm (lim := [dF, (7, 0, 64)]) (by decide +kernel) hb hH).swap)
    (by rw [e31]; exact hus) (by decide)).mono fun st2 h => h.imp_left fun ⟨g', hB⟩ => ⟨g', ?_⟩
  obtain ⟨hg, hcap, hal, hH2, hu⟩ := hB.p
  have c1 : Cfg a g' := ⟨(hg 21 (by decide) (by decide)).trans hc.mu, (hg 22 (by decide) (by decide)).trans hc.rho,
    (hg 23 (by decide) (by decide)).trans hc.arr, (hg 24 (by decide) (by decide)).trans hc.cnt⟩
  have g32 : g' 32 = g 32 := hg 32 (by decide) (by decide)
  have g33 : g' 33 = g 33 := hg 33 (by decide) (by decide)
  exact reword hB (j := 39) (n := 8) hcap (r := 7) (b := g' 38) (m := 64) rfl (vs := folds4) (ws := [6, 4, 4, 4])
    rfl hu rfl (by decide +kernel) ⟨⟨c1, (hg 35 (by decide) (by decide)).trans h35, (hg 36 (by decide) (by
        decide)).trans h36,
      (hg 34 (by decide) (by decide)).trans h34, g33.trans h33, by rw [g33]; exact l4, by rw [g33]; exact l5⟩,
      (hg 37 (by decide) (by decide)).trans e37, by rw [g32]; exact hal2, hal, hH2⟩

/-- **From 122 to the ladder's end**, with 5 or 6 levels. -/
theorem from_c122 (hp : NativeRustcX64.Placed code k) (hS : 336 ≤ S) (hE : Entry rt S σ0 a m0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtC a m0 k (c122 (.lit 8) folds4) (Q122 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, AtC a m0 k c123 (Q123 rt S σ0 a m0) g st) st := by
  obtain ⟨⟨hc, h35, h36, h34, h33, l4, l5⟩, h37, hal2, hal8, hH⟩ := hA.p
  obtain ⟨i, j, hμ, hρ⟩ := admissible_iff.mp hE.adm
  have hr4 := rho_lt hE
  have n1 : (nx (.var 37)).eval ((c122 (.lit 8) folds4).envAt k g st.data) = BitVec.ofNat 64 (a.ρ + 15) := nx_eval h37
  have hq : ∀ n, CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (g 33) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 3) =
      lastAt (negq (BitVec.ofNat 64 (16 + i.val))) n := fun n => by rw [h33, hμ]; rfl
  rw [h33, hμ] at l4 l5
  obtain ⟨d8, d9, dor⟩ := lad_end i
  refine hA.walk hp w122 ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ => .done _ ?_,
    fun st1 ⟨hm, hcd, hpc⟩ => .done _ ?_, fun st1 ⟨_, hcd, _⟩ => ?_, fun st1 ⟨_, hcd, _⟩ => ?_, fun st1 ⟨_, hcd, _⟩ =>
        ?_, trivial⟩
  · have hsh := lad5 i j ((hq 6).symm.trans hcd.1)
    rw [← hμ, ← hρ] at hsh
    refine ladder_end hE hS hA hm hpc (n := 5) (c := 8) (jr := 32) (jf := 38) (vr := rates4 ++ [.var 37])
      (vf := [.lit 6, .lit 4, .lit 4, .lit 4, .lit 4]) rfl rfl e123c (by decide +kernel) hc ⟨hal2, hal8⟩ (by decide)
      (by decide) (by decide) hH.swap (by rw [hsh]; rfl) ?_ (by rw [hsh]; rfl) (by rw [hsh]; simp; omega)
    rw [hsh]
    exact congrArg₂ List.cons hc.rho (congrArg₂ List.cons h35 (congrArg₂ List.cons h36 (congrArg₂ List.cons h34
      (congrArg₂ List.cons h37 rfl))))
  · have hsh := lad6 i j ((hq 7).symm.trans hcd.1)
    rw [← hμ, ← hρ] at hsh
    refine ladder_end hE hS hA hm hpc (n := 6) (c := 8) (jr := 32) (jf := 38) (vr := rates4 ++ [.var 37, nx (.var 37)])
      (vf := [.lit 6, .lit 4, .lit 4, .lit 4, .lit 4, .lit 4]) rfl rfl e123d (by decide +kernel) hc ⟨hal2, hal8⟩ (by
          decide)
      (by decide) (by decide) hH.swap (by rw [hsh]; rfl) ?_ (by rw [hsh]; rfl) (by rw [hsh]; simp; omega)
    rw [hsh]
    exact congrArg₂ List.cons hc.rho (congrArg₂ List.cons h35 (congrArg₂ List.cons h36 (congrArg₂ List.cons h34
      (congrArg₂ List.cons h37 (congrArg₂ List.cons n1 rfl)))))
  · exact absurd (d8.symm.trans ((hq 8).symm.trans hcd.1)) (by decide)
  · exact absurd (d9.symm.trans ((hq 9).symm.trans hcd.1)) (by decide)
  · have x7 := (hq 7).symm.trans hcd.2.2.1
    have x6 := (hq 6).symm.trans hcd.2.2.2.1
    rcases dor with h | h | h | h
    · exact absurd (l4.symm.trans h) (by decide)
    · exact absurd (l5.symm.trans h) (by decide)
    · exact absurd (x6.symm.trans h) (by decide)
    · exact absurd (x7.symm.trans h) (by decide)

/-- **From the entry to the ladder's end**, or a stop. -/
theorem ladder_step (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hgrow : GrowOnce ProverX64V3Clmul.Runtime.AllocAbort rt Sg growLabel)
    (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) (hStp : Names m0 k Stp) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c123 (Q123 rt S σ0 a m0) g st) ∨ Stp st)
      ⟨m0, Host.addrOf k⟩ := by
  have hS : 336 ≤ S := by omega
  refine Eventually.bind (start_step hp hE hS) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (to_c49 hp hmal hSg hE hStp hA) fun st h => h.elim (fun ⟨g, hA⟩ => ?_) fun h => .done _ (.inr
      h)
  refine Eventually.bind (to_c61 hp hmal hSg hE hStp hA) fun st h => h.elim (fun ⟨g, hA⟩ => ?_) fun h => .done _ (.inr
      h)
  refine Eventually.bind (to_c73 hp hgrow hStp rfl hSg hE hA) fun st h => h.elim (fun ⟨g, hA⟩ => ?_) fun h => .done _ (.inr
      h)
  refine Eventually.bind (to_c83 hp hgrow hStp rfl hSg hE hA) fun st h => h.elim (fun ⟨g, hA⟩ => ?_) fun h => .done _ (.inr
      h)
  refine Eventually.bind (from_c83 hp hgrow hStp rfl hSg hE hA) fun st h => h.elim (fun h => h.elim (fun h => .done _
      (.inl h))
    fun ⟨g, hA⟩ => ?_) fun h => .done _ (.inr h)
  refine Eventually.bind (to_c122 hp hgrow hStp rfl hSg hE hA) fun st h => h.elim (fun ⟨g, hA⟩ => ?_) fun h => .done _ (.inr
      h)
  exact (from_c122 hp hS hE hA).mono fun _ h => .inl h

end

end

end ProverAsm.Whir.X64.PcsOpen
