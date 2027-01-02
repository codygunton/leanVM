module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.MapsSize
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Const
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.HeadStep
public import ProverX64V3Clmul.Pool.FillEq.Task
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Tables
import ProverAsm.Heavy

/-!
# What `prove_layer` keeps while it builds `RowMaps` (x86-64)

- `MHeld`: the facts on memory from `3711` to the table's dispatch; `.eff`: across a stretch of the run;
- `Goes.ofL`: a piece that may end in a refused allocation;
- `part_keep`: a walk that writes a part of an object keeps the object's other bytes.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt scratchBlocks)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open Round

@[expose] public section

/-- The blocks that the code keeps while it builds `RowMaps`. -/
abbrev mBl (a : LayerArgs) (P : Ptrs2) (B V C : BitVec 64) : List Region := (V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length

/-- **What the code keeps from `3711` on.** -/
structure MHeld [Kraken.Labels] (a : LayerArgs) (d : Nat) (m0 : MachineData) (P : Ptrs2) (B V C : BitVec 64) (x : LayerState) (m : MachineData) : Prop where
  sk : SkHeld a d m0 P x m
  new : NewHeld a m0 (p3 P B V C) x.s m
  sizes : SizeHeld a m0 m
  scratch : FW m0 m 1824 (reg m0 .rcx).toNat

/-- The frame's ranges of `MHeld`. -/
abbrev mhR : List (Nat × Nat) := skR ++ newR ++ sizeR ++ [(1824, 1832)]

end

public section

theorem nil_ob {α : Type} {l : α → Prop} : ∀ x ∈ ([] : List α), l x := fun _ h ↦ absurd h List.not_mem_nil

section
variable [Kraken.Labels] {a : LayerArgs} {d : Nat} {m0 m m' : MachineData} {P : Ptrs2} {B V C : BitVec 64} {x : LayerState}

theorem MHeld.eff {rt : Runtime} {S : Nat} {K : List Region} {W : List (Nat × Nat)} (H : MHeld a d m0 P B V C x m) (E : Eff (a.call rt S m0) K W m.dmem m'.dmem) (hW : offR mhR W = true)
    (hK : ∀ b ∈ mBl a P B V C, b ∈ K) : MHeld a d m0 P B V C x m' := by
  have hd := E.fr hW
  have sf : ∀ {R : List (Nat × Nat)}, (∀ ab ∈ R, ab ∈ mhR) → Same (FrB m0 R) m.dmem m'.dmem := fun hR q hq ↦ hd q (hq.mem hR)
  have s := H.sizes
  exact ⟨H.sk.to (sf fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))) (E.bls fun _ h ↦ hK _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))),
    H.new.to (sf fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))) (E.bls fun _ h ↦ hK _ (by simp only [roundBl, mBl, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
    ⟨fwSame hd (by decide) s.written, ⟨fwSame hd (by decide) s.table.1, fwSame hd (by decide) s.table.2⟩, fwSame hd (by decide) s.rest, fwSame hd (by decide) s.seg, fwSame hd (by decide) s.nLog,
      fwSame hd (by decide) s.pads.1, fwSame hd (by decide) s.pads.2⟩, fwSame hd (by decide) H.scratch⟩

/-- Words of a block that a stretch keeps. -/
theorem Eff.word {c : LCall} {K : List Region} {W : List (Nat × Nat)} {d1 d2 : DataMem} (E : Eff c K W d1 d2) {b : Region} (hb : b ∈ K) {o n v : Nat} (ho : o + n ≤ b.2) (h : WordAt d1 (b.1 + BitVec.ofNat 64 o) n v) :
    WordAt d2 (b.1 + BitVec.ofNat 64 o) n v := wordSame (E.blk hb) h fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_of_lt _ (by omega)

end

variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s0 st st' : MachineState} {M : MachineState → Prop}

/-- **A piece that may end in a refused allocation.** -/
theorem Goes.ofL {A : MachineState → Prop} (h : Eventually (step1 Host.exe) (OutL k st A) st) (h' : ∀ s, A s → Goes k s0 M s) : Goes k s0 M st := fun hr ↦
  (eventually_reaches h).bind fun s ⟨h1, h2⟩ ↦ h1.elim (fun h1 ↦ h' s h1 (hr.trans h2)) fun h1 ↦ .done _ ⟨hr.trans h2, .inr (reach_refused hr h1)⟩

/-- **A word of the written region off the ranges that the walk writes.** -/
theorem hp_word (he : LEntry c) (R : LRun c lines bl sp pf pv σ st.data) {env : Env} {T : To} (W : Went k c lines bl sp pf pv σ env T st st') {r : Nat} {R' : List (Nat × Nat)} {b : Region} (hp : T.hp = [(r, R')])
    (hr : env.regions[r]? = some b) (hb : KeptB c bl b) {u n v : Nat} (hu : u + n ≤ b.2) (ho : ∀ i < n, OffR R' (u + i)) (h : WordAt st.data.dmem (b.1 + BitVec.ofNat 64 u) n v) : WordAt st'.data.dmem (b.1 + BitVec.ofNat 64 u) n v :=
  h.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine W.byte (hb.keep he R (inRange_of_lt _ (by omega))) fun y hy b' n' hb' j hj e ↦ ?_
    rw [hp] at hy
    obtain rfl := List.mem_singleton.mp hy
    obtain rfl := Option.some.inj (hr.symm.trans hb')
    have hN := hb.ok he R
    unfold NoWrap at hN
    have e' := congrArg BitVec.toNat e
    simp only at hN hj hu e'
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at e'
    obtain rfl : u + i = j := by omega
    exact ho i hi

/-- **A walk that writes the part `x` of an object** keeps the object's other bytes. -/
theorem part_keep (he : LEntry c) (R : LRun c lines bl sp pf pv σ st.data) {fx : List Fx} {x : Ob} {r : List Ob} {j : Nat} {T : To} (W : Went k c lines bl sp pf pv σ (oE st.data c fx [x] r j) T st st')
    (hT : ∀ y ∈ T.hp, y.1 = fx.length + 1) (hb : KeptB c bl x.b) (hx : x.o + x.n ≤ x.b.2) {u : Nat} (hu : u < x.b.2) (ho : u < x.o ∨ x.o + x.n ≤ u) :
    st'.data.dmem.get? (x.b.1 + BitVec.ofNat 64 u) = st.data.dmem.get? (x.b.1 + BitVec.ofNat 64 u) := by
  refine W.byte (hb.keep he R (inRange_of_lt _ hu)) fun y hy b n hb' i hi e ↦ ?_
  have h1 := sE_w (m := st.data) (c := c) (fx := fx) (w := [x].map Ob.reg) (r := r.map Ob.reg) (ret := (Host.addrOf j).toBitVec) (i := 0) (b := x.reg) rfl
  rw [Nat.add_zero, ← hT y hy, hb'] at h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
  have hN := hb.ok he R
  unfold NoWrap at hN
  have e' := congrArg BitVec.toNat e
  rw [Prove.add_add_ofNat] at e'
  have hi : i < x.n := hi
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at e'
  omega

/-- A word of the object off the part. -/
theorem part_word (he : LEntry c) (R : LRun c lines bl sp pf pv σ st.data) {fx : List Fx} {x : Ob} {r : List Ob} {j : Nat} {T : To} (W : Went k c lines bl sp pf pv σ (oE st.data c fx [x] r j) T st st')
    (hT : ∀ y ∈ T.hp, y.1 = fx.length + 1) (hb : KeptB c bl x.b) (hx : x.o + x.n ≤ x.b.2) {u n v : Nat} (hu : u + n ≤ x.b.2) (ho : u + n ≤ x.o ∨ x.o + x.n ≤ u) (h : WordAt st.data.dmem (x.b.1 + BitVec.ofNat 64 u) n v) :
    WordAt st'.data.dmem (x.b.1 + BitVec.ofNat 64 u) n v := h.of_agree fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact part_keep he R W hT hb hx (by omega) (by omega)

omit [Host] in
/-- The frame's places that are `16` more than a multiple of `32` are aligned. -/
theorem alF_ok [Kraken.Labels] (he : LEntry c) {m : MachineData} {fx : List Fx} {w r : List Region} {ret : BitVec 64} {os : List Nat} (h : (os.all fun o ↦ decide (o % 32 = 16 ∧ o < 74480)) = true) :
    AllOf (fun p : Sym × Nat ↦ (p.1.eval (sE m c fx w r ret)).toNat < p.2) (alF os) := allOf_of fun p hp ↦ by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h1, h2⟩ := of_decide_eq_true (List.all_eq_true.mp h o ho)
  refine Round.align_eval (o := o) (k := 5) (b := c.l) (sz := 74480) rfl rfl (by decide) ?_
  have h := he.l_ok
  have := (rspOf c.m0).isLt
  rw [show (c.l + BitVec.ofNat 64 o).toNat = c.l.toNat + o from NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  have := h.2.1
  show (c.l.toNat + o) % 32 = 0
  omega

/-- **A call of `memcpy` within the frame**: `n` bytes from its byte `os` to its byte `od`. -/
theorem cpyG {S' : Nat} (L : Lib c S') (he : LEntry c) {j : Nat} (H : AtCall k c lines bl sp pf pv σ "memcpy" j st) {od os n : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 od) (hsi : reg st.data .rsi = c.l + BitVec.ofNat 64 os)
    (hn : reg st.data .rdx = BitVec.ofNat 64 n) (h0 : 0 < n) (h1 : 16 ≤ od ∧ od + n ≤ 74480) (h2 : os + n ≤ 74480) (h3 : od + n ≤ os ∨ os + n ≤ od)
    (cont : ∀ st', AtL k c lines bl sp pf pv σ j st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ K, (∀ b ∈ K, KeptB c bl b) → Eff c K [(0, 16), (od, od + n)] st.data.dmem st'.data.dmem) →
      (∀ i < n, st'.data.dmem.get? (c.l + BitVec.ofNat 64 (od + i)) = st.data.dmem.get? (c.l + BitVec.ofNat 64 (os + i))) → Goes k s0 M st') : Goes k s0 M st := fun hr ↦ by
  obtain ⟨-, -, l3, l4⟩ := he.l_ok
  have hl := (rspOf c.m0).isLt
  have m1 := ToSkip.fr_map he H.run (o := os) (n := n) h2
  refine H.memcpy L he hr hdi hsi (by rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) h0 (ToSkip.fr_nw he h1.2) m1 (ToSkip.fr_nw he h2)
    (by unfold Apart; rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]; omega) (dr := [(0, 16), (od, od + n)]) (ToSkip.fr_dst h1.1 h1.2 (by simp)) (List.mem_cons_self ..)
    fun st' H' K' B' hr' ↦ cont st' H' K'.regs (fun K hK ↦ K'.lst.eff fun b hb q hq ↦ ⟨(hK b hb).keep he H.run hq, id, fun hq' ↦ ?_⟩) (fun i hi ↦ ?_) hr'
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq'
    rw [Prove.add_add_ofNat] at hq
    exact ((hK b hb).keep he H.run hq).2.2 (he.frameOk.1.frame_stack (show od + i < 74480 by omega))
  · have := copy_get B' m1 hi
    rwa [Prove.add_add_ofNat, Prove.add_add_ofNat] at this

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.MHeld.eff
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.part_word
