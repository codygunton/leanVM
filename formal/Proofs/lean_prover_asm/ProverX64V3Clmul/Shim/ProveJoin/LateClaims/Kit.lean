module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Go
public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Cuts
import ProverAsm.Heavy

/-!
# The state on the way from the table sumcheck to the Keccak reduction

- `Here`: the run is at a directive, with the blocks `own`; what the code has not written is as in the memory `d0` of the start.
- `Here.leaf`, `Here.free`: the state at a leaf of a walk, and after a call of `free`.
- `VecIs`: a `Vec`'s capacity and buffer, with the block that its drop frees.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen OwnSame own_seen got_seen own_live got_own own_nodup own_eq own_apart frOf)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The run is at directive `i`**, `s0` its start, with the blocks `own`: the frame is as in `d0` outside the ranges `L`, and so are the blocks `kp`. -/
structure Here [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat)
    (k : Nat) (s0 : MachineState) (L : List (Nat × Nat)) (d0 : DataMem) (i : Nat) (own kp : List (BitVec 64 × Nat)) (σ' : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  kept : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data
  frame : FrSame m0 L d0 st.data.dmem
  same : OwnSame kp d0 st.data.dmem
  reach : Reaches s0 st

/-- **The `Vec` at `o` from `p` has the block `b`**: none, if its capacity is 0. -/
def VecIs (d : DataMem) (p : BitVec 64) (o : Nat) (b : Option (BitVec 64 × Nat)) : Prop :=
  ∃ cap ptr : BitVec 64, WordAt d (p + BitVec.ofNat 64 o) 8 cap.toNat ∧ WordAt d (p + BitVec.ofNat 64 (o + 8)) 8 ptr.toNat ∧ (cap = 0 ∧ b = none ∨ cap ≠ 0 ∧ ∃ n, b = some (ptr, n))

/-- The ranges `L'` lie in those of `L`. -/
abbrev within (L' L : List (Nat × Nat)) : Bool := L'.all fun r ↦ Nat.ble r.2 r.1 || L.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2

end

public section

/-! ## Values -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem bv_add64 (x y : BitVec 64) : BinOp.add.apply .W64 x y = x + y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x + BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

omit [Kraken.Labels] in
theorem bv_sub64 (x y : BitVec 64) : BinOp.sub.apply .W64 x y = x - y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x - BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

omit [Kraken.Labels] in
theorem bv_eq64 (x y : BitVec 64) : CmpOp.eq.apply .W64 x y = decide (x = y) := by
  show (BitVec.setWidth 64 x == BitVec.setWidth 64 y) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
  rfl

theorem isE_iff {E : Env} {a b : Sym} {t : Bool} (h : (isE a b).eval E = t) : t = true ↔ a.eval E = b.eval E := by
  rw [← h]
  show CmpOp.eq.apply .W64 _ _ = true ↔ _
  rw [bv_eq64, decide_eq_true_eq]

theorem isZ_iff {E : Env} {a : Sym} {t : Bool} (h : (isZ a).eval E = t) : t = true ↔ a.eval E = 0 := by
  refine (isE_iff h).trans ?_
  show BinOp.and.apply .W64 _ _ = 0 ↔ _
  show BitVec.setWidth 64 (BitVec.setWidth 64 _ &&& BitVec.setWidth 64 _) = 0 ↔ _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.and_self]

theorem ad_eval (E : Env) (a b : Sym) : (ad a b).eval E = a.eval E + b.eval E := bv_add64 _ _

theorem ptr_eval (E : Env) (r o : Nat) : (Sym.ptr r (o : Int)).eval E = E.base r + BitVec.ofNat 64 o := by
  show E.base r + BitVec.ofInt 64 _ = _
  rw [BitVec.ofInt_natCast]

theorem ptr0_eval (E : Env) (r : Nat) : (Sym.ptr r 0).eval E = E.base r := (ptr_eval E r 0).trans (BitVec.add_zero _)

/-- A register at the start of a region. -/
theorem reg_base {E : Env} {x p : BitVec 64} {r : Nat} (h : x = p) (hE : E.base r = p) : x = (Sym.ptr r 0).eval E := h.trans ((ptr0_eval E r).trans hE).symm

/-- `n - 1`, as the code has it. -/
theorem pred_eval {E : Env} {v : Sym} {n : Nat} (h : v.eval E = BitVec.ofNat 64 (n + 1)) : (pred v).eval E = BitVec.ofNat 64 n := by
  show BinOp.sub.apply .W64 _ _ = _
  rw [bv_sub64, h, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

end

theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢
  omega

theorem filter_head {b : BitVec 64 × Nat} {l : List (BitVec 64 × Nat)} (h : (b :: l).Nodup) : (b :: l).filter (· ∉ [b]) = l := by
  obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
  rw [List.filter_cons_of_neg (by simp)]
  refine List.filter_eq_self.mpr fun c hc ↦ ?_
  simp only [List.mem_singleton, decide_eq_true_eq]
  rintro rfl
  exact h1 hc

theorem frSame_add {m0 : MachineData} {L L' : List (Nat × Nat)} {d d' d'' : DataMem} (h : FrSame m0 L d d') (h' : FrSame m0 L' d' d'') (hl : within L' L = true) : FrSame m0 L d d'' := fun i hi hr ↦
  (h'.mono hl i hi hr).trans (h i hi hr)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own' kp kp' : List (BitVec 64 × Nat)} {k i : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {L : List (Nat × Nat)} {d0 : DataMem}

local notation "Here'" => Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 L d0

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0)
include H

theorem same_leaf (h : Here' i own kp σ' st) (hk : ∀ b ∈ kp, b ∈ own) {rs : List (BitVec 64 × Nat)} {E : Env} {e : Exp} (G : Got S m0 rs E k e st.data.dmem s0 st') (hno : (e.lim.all fun p ↦ !Nat.beq p.1 1) = true) :
    OwnSame kp d0 st'.data.dmem := h.same.trans fun b hb q hq ↦ G.off q (h.kept.own_stk H (hk b hb) hq) fun p hp h1 ↦ by
  have := List.all_eq_true.mp hno p hp
  simp [h1] at this

/-- **A leaf of a walk at a directive**, which wrote the frame only. -/
theorem Here.leaf (h : Here' i own kp σ' st) (hk : ∀ b ∈ kp, b ∈ own) {rs : List (BitVec 64 × Nat)} {E : Env} {n : Nat} {conds : List (SBool × Bool)} {regs : List (Reg64 × Sym)} {words : List Write} {fl : List (Nat × Nat)}
    {v : List (RegMm × List Sym)} (G : Got S m0 rs E k (BusTables.here n conds regs words fl v) st.data.dmem s0 st') (K : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data)
    (hl : within (frOf (BusTables.here n conds regs words fl v).lim) L = true) (hno : ((BusTables.here n conds regs words fl v).lim.all fun p ↦ !Nat.beq p.1 1) = true) : Here' n own kp σ' st' :=
  ⟨G.pc, K, frSame_add h.frame G.frame hl, same_leaf H h hk G hno, G.reach⟩

/-- **After a leaf at `free`**, called with the first of the held blocks. -/
theorem Here.free (hfree : FreeSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) {b : BitVec 64 × Nat} (h : Here' i (b :: own) kp σ' st) (hk : ∀ c ∈ kp, c ∈ b :: own) (hk' : ∀ c ∈ kp', c ∈ own ∧ c ∈ kp) {rs : List (BitVec 64 × Nat)} {E : Env} {n : Nat}
    {conds : List (SBool × Bool)} {regs : List (Reg64 × Sym)} {words : List Write} {fl : List (Nat × Nat)} (G : Got S m0 rs E k (into "free" n conds regs words fl) st.data.dmem s0 st')
    (K : KeptAt rt S σ T pool wp tb cell sc 2944 blocks W m0 σ' lines' (b :: own) st'.data)
    (hl : within (frOf (into "free" n conds regs words fl).lim) L = true) (hno : ((into "free" n conds regs words fl).lim.all fun p ↦ !Nat.beq p.1 1) = true) (hdi : reg st'.data .rdi = b.1)
    (cont : ∀ st'' σ'', Here' n own kp' σ'' st'' → (∀ r, calleeSaved r = true → reg st''.data r = reg st'.data r) → (∀ o v, o + 8 ≤ 2888 → WordAt st'.data.dmem (fr m0 o) 8 v → WordAt st''.data.dmem (fr m0 o) 8 v) →
      Eventually (step1 Host.exe) R st'') : Eventually (step1 Host.exe) R st' := by
  have hn := filter_head (own_nodup h.kept)
  refine free_step H hfree hSr K (b := b) List.mem_cons_self G.pc.1 hdi G.reach fun st'' σ'' K' A ↦ ?_
  rw [hn] at K' A
  refine cont st'' σ'' ⟨A.pc.trans G.pc.2, K', frSame_add (frSame_add h.frame G.frame hl) A.frame rfl, ((same_leaf H h hk G hno).sub fun c hc ↦ (hk' c hc).2).trans (A.blocks.sub fun c hc ↦ (hk' c hc).1), A.reach⟩ A.regs
    fun o v ho hw ↦ A.frame.word (by rfl) ho hw

/-! ## The regions of the templates -/

/-- A held block and the GOT slot of a function of the runtime. -/
theorem block_got (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) {b : BitVec 64 × Nat} (hb : b ∈ own) {l : Label} (hl : l ∈ runtimeSyms) {o n : Nat} (ho : o + n ≤ b.2) (h0 : 0 < n) :
    (∀ r ∈ [(b.1 + BitVec.ofNat 64 o, n), (gotAddr l, 8)], Seen S m0 st.data.dmem r) ∧ [(b.1 + BitVec.ofNat 64 o, n), (gotAddr l, 8)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have s1 := (own_seen H h hb).part ho h0
  have s2 := got_seen H h hl
  refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact s1
    · rw [List.mem_singleton.mp hr]; exact s2
  · rw [List.mem_singleton.mp hr]
    have ha := got_own h hl hb
    have hw := (own_live h hb).2.1
    have e : (b.1 + BitVec.ofNat 64 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by unfold NoWrap at hw; omega)
    unfold Apart at ha ⊢
    simp only [e]
    omega

/-- A GOT slot alone. -/
theorem got_only (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) {l : Label} (hl : l ∈ runtimeSyms) :
    (∀ r ∈ [(gotAddr l, 8)], Seen S m0 st.data.dmem r) ∧ [(gotAddr l, 8)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
  ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H h hl, List.pairwise_singleton _ _⟩

omit H in
theorem got_word (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) {l : Label} (hl : l ∈ runtimeSyms) :
    WordAt st.data.dmem (gotAddr l + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! l).toBitVec.toNat := by
  rw [BitVec.add_zero]
  exact (h.run.1.2.2.1 l hl).1

omit H in
theorem free_sym : "free" ∈ runtimeSyms := by decide +kernel
omit H in
theorem malloc_sym : "malloc" ∈ runtimeSyms := by decide +kernel

omit H in
theorem VecIs.keep {d d' : DataMem} {p : BitVec 64} {o : Nat} {b : Option (BitVec 64 × Nat)} (h : VecIs d p o b) (hs : ∀ i < o + 16, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : VecIs d' p o b := by
  obtain ⟨cap, ptr, h1, h2, h3⟩ := h
  exact ⟨cap, ptr, h1.of_agree fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega), h2.of_agree fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega), h3⟩

end

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
