module

public import ProverAsm.Bus.X64.Products.Round.Frame
public import ProverAsm.Bus.X64.Products.Kit.PathRo
public import ProverAsm.Bus.X64.Products.Two.EqRun
public import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# What the closures of the first messages read

`weights_in`, `v_env`, `r_env`: the environments of `vertical::message` and of `round_message_scalar`'s window, from the `SplitEq` at 1216, a tree's state and the words that the code writes. They read the blocks of both and
the pieces `vIn`, `rIn` of the frame, and they hold in each memory that has these bytes (`Reads`).
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Model.Gkr (SplitEq)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The pieces of the frame that `vertical::message` reads, with its environment at `o`: that, the number of the groups, the `SplitEq`. -/
def vIn (o : Nat) : List (Nat × Nat) := [(o, 48), (1680, 8), (1216, 80)]

/-- The pieces of the frame that `round_message_scalar`'s window reads for the tree `t`: its environment, the width, the number of the full pairs, the coarsened runs' `Vec`, the `SplitEq`, the address of the tree's state, the
`Vec` of its scalars. -/
def rIn (t : Nat) : List (Nat × Nat) := [(2336, 40), (648, 8), (1416, 8), (992, 24), (1216, 80), (2312, 8), (1808 + 104 * t, 24)]

/-- **The tree's stored scalars and runs of ones**: the facts that the closures read of a tree's state `s` in the buffers `b`. -/
structure Stored (d : DataMem) (b : TreeBufs) (s : Layer) : Prop where
  values : EsAt d b.vp s.values.toList
  ones : RangesAt d b.op s.ones
  vcap : s.values.size ≤ b.vcap
  ocap : s.ones.length ≤ b.ocap
  wrap : 24 * s.values.size < 2 ^ 63

end

public section

/-- The bytes of a prefix of a buffer are in its block. -/
theorem buf_in {own : List (BitVec 64 × Nat)} {b : Buf} {z n : Nat} (hb : ∀ x ∈ b.block z, x ∈ own) (hn : n ≤ b.cap) {q : BitVec 64} (hq : InRange b.ptr (z * n) q) : InRegions own q := by
  have hz : 0 < z * n := by unfold InRange at hq; omega
  have hn0 : n ≠ 0 := fun h ↦ by rw [h, Nat.mul_zero] at hz; omega
  exact ⟨(b.ptr, z * b.cap), hb _ (by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_singleton_self _), Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left _ hn)⟩

theorem Stored.keep {own : List (BitVec 64 × Nat)} {d d' : DataMem} {b : TreeBufs} {s : Layer} (h : Stored d b s) (ho : ∀ q, InRegions own q → d'.get? q = d.get? q) (hb : ∀ x ∈ b.blocks, x ∈ own) : Stored d' b s := by
  have v : ∀ x ∈ (Buf.mk b.vp b.vcap).block 24, x ∈ own := fun x hx ↦ hb x (List.mem_append_left _ (List.mem_filter.mpr (by
    unfold Buf.block at hx
    split at hx
    · cases hx
    · rename_i h0
      rw [List.mem_singleton.mp hx]
      exact ⟨List.mem_cons_self, by simpa using Nat.pos_of_ne_zero h0⟩)))
  exact { h with
    values := Ag.es h.values fun i hi ↦ ho _ (buf_in (n := s.values.size) v h.vcap (inRange_lt' (by rwa [Array.length_toList] at hi)))
    ones := Ag.ranges h.ones fun i hi ↦ ho _ (buf_in (b := ⟨b.op, b.ocap⟩) (n := s.ones.length) (fun x hx ↦ hb x (List.mem_append_right _ hx)) h.ocap (inRange_lt' hi)) }

/-- **From a tree's state.** -/
theorem stored_of {d : DataMem} {p : BitVec 64} {b : TreeBufs} {s : Layer} {t : Array E} {i : Nat} (h : TreeStateAt d p b s t i) (hi : i ≤ 56) (hg : s.groups = #[]) : Stored d b s := by
  have hr : s.rows = s.values := ProverAsm.Model.Gkr.rows_of_groups s hg
  obtain ⟨h4, hle, -⟩ := h.ok.rep
  rw [hr, h.ok.rows] at hle
  have h2 : 2 ^ i ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hi
  obtain ⟨⟨⟨c, hc, -, -, hcl, -⟩, hv⟩, hcap, -, ⟨q, ⟨c', hc', hq, -⟩, ho⟩, -⟩ := h.layer
  obtain ⟨-, -, -, -, -, -, hop⟩ := h.bufs
  have e : q = b.op := by
    have := ProverAsm.Contract.Layout.usize_unique (by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at hq; exact hq) hop
    exact BitVec.eq_of_toNat_eq this
  exact ⟨hv, e ▸ ho, by rw [ProverAsm.Contract.Layout.usize_unique hcap hc]; simpa using hcl, h.onesCap.2, by omega⟩

/-! ## The environments -/

section
variable {m0 : MachineData} {hold : List (BitVec 64 × Nat)} {F : List (Nat × Nat)}

theorem in_frame {r : Nat × Nat} (hr : r ∈ F) {o n : Nat} (h1 : r.1 ≤ o) (h2 : o + n ≤ r.1 + r.2) : Within (TaskIn m0 hold F) (gf m0 o) n := fun i hi ↦ .inr ⟨r, hr, by
  rw [off, ← gf_add, show o + i = r.1 + (o - r.1 + i) by omega, gf_add]
  exact inRange_lt' (by omega)⟩

theorem ag_frame {d d' : DataMem} (h : ∀ q, TaskIn m0 hold F q → d'.get? q = d.get? q) {r : Nat × Nat} (hr : r ∈ F) {o n : Nat} (h1 : r.1 ≤ o) (h2 : o + n ≤ r.1 + r.2) : Ag d d' (gf m0 o) n := fun i hi ↦
  h _ (in_frame hr h1 h2 i hi)

theorem in_hold {b : Buf} {z n : Nat} (hb : ∀ x ∈ b.block z, x ∈ hold) (hn : n ≤ b.cap) : Within (TaskIn m0 hold F) b.ptr (z * n) := fun _ hi ↦ .inl (buf_in hb hn (inRange_lt' hi))

/-- A buffer's `Vec`, as the contracts state it. -/
theorem vec_of {d : DataMem} {b : Buf} {a : BitVec 64} {n : Nat} (h : b.At d a n) : VecAt d a b.ptr n := ⟨b.cap, h.cap, h.ptr, h.len, h.le, h.small, h.ne, h.aligned⟩

theorem val_blocks {b : TreeBufs} (hb : ∀ x ∈ b.blocks, x ∈ hold) : (∀ x ∈ (Buf.mk b.vp b.vcap).block 24, x ∈ hold) ∧ ∀ x ∈ (Buf.mk b.op b.ocap).block 16, x ∈ hold := by
  refine ⟨fun x hx ↦ hb x (List.mem_append_left _ (List.mem_filter.mpr ?_)), fun x hx ↦ hb x (List.mem_append_right _ hx)⟩
  unfold Buf.block at hx
  split at hx
  · cases hx
  · rename_i h0
    rw [List.mem_singleton.mp hx]
    exact ⟨List.mem_cons_self, by simpa using Nat.pos_of_ne_zero h0⟩

/-- **The `SplitEq` at a place of the frame**, as the closures read it. -/
theorem weights_in [Host] {o : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw' X : List (BitVec 64 × Nat)}
    (H : Home rt S σ T pool wp tb cell sc blocks rw' X m0) {d : DataMem} {W : EqBufs} {eq : SplitEq} (h : WeightsAt d (gf m0 o) W eq) (hW : ∀ x ∈ W.blocks, x ∈ hold) (hF : (o, 80) ∈ F) (ho : o + 80 ≤ 3072 := by decide) :
    SplitEq8At (TaskIn m0 hold F) d (gf m0 o) eq := by
  have v1 := vec_of h.lo.1
  have v2 := vec_of h.hi.1
  rw [← Array.length_toList] at v1 v2
  have i1 : Within (TaskIn m0 hold F) W.lo.ptr (24 * eq.lo.size) := in_hold (fun x hx ↦ hW x (List.mem_append_left _ (List.mem_append_left _ hx))) h.lo.1.le
  have i2 : Within (TaskIn m0 hold F) W.hi.ptr (24 * eq.hi.size) := in_hold (fun x hx ↦ hW x (List.mem_append_left _ (List.mem_append_right _ hx))) h.hi.1.le
  exact ⟨⟨⟨⟨_, v1, h.lo.2⟩, ⟨_, v2, h.hi.2⟩, h.loBits⟩, in_frame hF (Nat.le_refl _) (Nat.le_refl _), _, _, ⟨v1, h.lo.2⟩, ⟨v2, h.hi.2⟩, i1, i2⟩, gf_wrap H ho, W.lo8.ptr, vec_of h.lo8.1, h.lo8.2.2.1,
    by have := h.lo8.2.1; omega, in_hold (fun x hx ↦ hW x (List.mem_append_right _ hx)) h.lo8.1.le, h.lo8.2.2.2⟩

theorem weights_keep {o : Nat} {d d' : DataMem} (h : ∀ q, TaskIn m0 hold F q → d'.get? q = d.get? q) {W : EqBufs} {eq : SplitEq} (hw : WeightsAt d (gf m0 o) W eq) (hW : ∀ x ∈ W.blocks, x ∈ hold) (hF : (o, 80) ∈ F) :
    WeightsAt d' (gf m0 o) W eq := hw.keep (ag_frame h hF (Nat.le_refl _) (Nat.le_refl _)) (own := hold) (fun b hb q hq ↦ h q (.inl ⟨b, hb, hq⟩)) hW

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw' X : List (BitVec 64 × Nat)}
  (H : Home rt S σ T pool wp tb cell sc blocks rw' X m0) {m : MachineData} {W : EqBufs} {eq : SplitEq} {b : TreeBufs} {s : Layer}
include H

/-- **The environment of `vertical::message`** at `o` in the frame. -/
theorem v_env {o : Nat} (ho : o + 48 ≤ 3072) (hw : WeightsAt m.dmem (gf m0 1216) W eq) (hs : Stored m.dmem b s) (hW : ∀ x ∈ W.blocks, x ∈ hold) (hb : ∀ x ∈ b.blocks, x ∈ hold)
    (w0 : FW m0 m o (gf m0 1680).toNat) (w1 : FW m0 m (o + 8) (gf m0 1216).toNat) (w2 : FW m0 m (o + 16) b.op.toNat) (w3 : FW m0 m (o + 24) s.ones.length) (w4 : FW m0 m (o + 32) b.vp.toNat)
    (w5 : FW m0 m (o + 40) s.values.size) (wg : FW m0 m 1680 ((s.values.size + 63) / 64)) :
    Reads (TaskIn m0 hold (vIn o)) (fun d ↦ VMessageEnvAt (TaskIn m0 hold (vIn o)) d (gf m0 o) s.values s.ones eq) m.dmem := fun d' hd ↦ by
  have m1 : (o, 48) ∈ vIn o := .head _
  have m2 : (1680, 8) ∈ vIn o := .tail _ (.head _)
  have m3 : (1216, 80) ∈ vIn o := .tail _ (.tail _ (.head _))
  have u : ∀ {i v : Nat}, i + 8 ≤ 48 → FW m0 m (o + i) v → UsizeAt d' (off (gf m0 o) i) v := fun {i v} hi h ↦ by
    rw [off, ← gf_add]
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt (Ag.word h (ag_frame hd m1 (by omega) (by omega))) (h.2 ▸ wordOf_lt_pow _ _ 8)
  have hs' := hs.keep (own := hold) (fun q hq ↦ hd q (.inl hq)) hb
  obtain ⟨b1, b2⟩ := val_blocks hb
  refine ⟨gf m0 1680, gf m0 1216, b.op, b.vp, ?_, u (i := 8) (by decide) w1, u (i := 16) (by decide) w2, gf_wrap H ho, gf_wrap H (by decide), u (i := 24) (by decide) w3, u (i := 32) (by decide) w4, u (i := 40) (by decide) w5,
    ProverAsm.Bus.X64.usizeAt_of_wordAt (Ag.word wg (ag_frame hd m2 (Nat.le_refl _) (Nat.le_refl _))) (wg.2 ▸ wordOf_lt_pow _ _ 8), weights_in H (weights_keep hd hw hW m3) hW m3, hs'.ones, hs'.values,
    in_frame m1 (Nat.le_refl _) (Nat.le_refl _), in_frame m2 (Nat.le_refl _) (Nat.le_refl _), in_hold (b := ⟨b.op, b.ocap⟩) b2 hs.ocap, in_hold (b := ⟨b.vp, b.vcap⟩) b1 hs.vcap⟩
  have := u (i := 0) (by decide) w0
  rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **The environment of a window of `round_message_scalar`** at 2336, for the tree `t`, whose runs are coarsened in the buffer `c`. -/
theorem r_env {t R fp : Nat} {c : Buf} {id : List (Nat × Nat)} (ht : t < 3) (hw : WeightsAt m.dmem (gf m0 1216) W eq) (hs : Stored m.dmem b s) (hW : ∀ x ∈ W.blocks, x ∈ hold) (hb : ∀ x ∈ b.blocks, x ∈ hold)
    (hc : c.At m.dmem (gf m0 992) id.length) (hr : RangesAt m.dmem c.ptr id) (hcb : ∀ x ∈ c.block 16, x ∈ hold) (hv : VecAt m.dmem (gf m0 (1808 + 104 * t)) b.vp s.values.size)
    (w0 : FW m0 m 2336 (gf m0 648).toNat) (w1 : FW m0 m 2344 (gf m0 1416).toNat) (w2 : FW m0 m 2352 (gf m0 992).toNat) (w3 : FW m0 m 2360 (gf m0 1216).toNat) (w4 : FW m0 m 2368 (gf m0 2312).toNat)
    (u0 : FW m0 m 648 R) (u1 : FW m0 m 1416 fp) (u2 : FW m0 m 2312 (gf m0 (1808 + 104 * t)).toNat) :
    Reads (TaskIn m0 hold (rIn t)) (fun d ↦ RmsEnvAt (TaskIn m0 hold (rIn t)) d (gf m0 2336) R fp id eq s.values) m.dmem := fun d' hd ↦ by
  have m1 : (2336, 40) ∈ rIn t := .head _
  have m2 : (648, 8) ∈ rIn t := .tail _ (.head _)
  have m3 : (1416, 8) ∈ rIn t := .tail _ (.tail _ (.head _))
  have m4 : (992, 24) ∈ rIn t := .tail _ (.tail _ (.tail _ (.head _)))
  have m5 : (1216, 80) ∈ rIn t := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have m6 : (2312, 8) ∈ rIn t := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have m7 : (1808 + 104 * t, 24) ∈ rIn t := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have u : ∀ {r : Nat × Nat} {o v : Nat}, r ∈ rIn t → r.1 ≤ o → o + 8 ≤ r.1 + r.2 → FW m0 m o v → UsizeAt d' (gf m0 o) v := fun {r o v} hr h1 h2 h ↦
    ProverAsm.Bus.X64.usizeAt_of_wordAt (Ag.word h (ag_frame hd hr h1 h2)) (h.2 ▸ wordOf_lt_pow _ _ 8)
  have hs' := hs.keep (own := hold) (fun q hq ↦ hd q (.inl hq)) hb
  obtain ⟨b1, -⟩ := val_blocks hb
  have hc' : c.At d' (gf m0 992) id.length := hc.keep (ag_frame hd m4 (Nat.le_refl _) (Nat.le_refl _))
  have hr' : RangesAt d' c.ptr id := Ag.ranges hr fun i hi ↦ hd _ (.inl (buf_in hcb hc.le (inRange_lt' hi)))
  have hv' : VecAt d' (gf m0 (1808 + 104 * t)) b.vp s.values.size := by
    obtain ⟨cap, x0, x1, x2, x3⟩ := hv
    have a : Ag m.dmem d' (gf m0 (1808 + 104 * t)) 24 := ag_frame hd m7 (Nat.le_refl _) (Nat.le_refl _)
    exact ⟨cap, Ag.usize x0 (a.head (by omega)), Ag.usize x1 (a.part (by omega)), Ag.usize x2 (a.part (by omega)), x3⟩
  have oo : ∀ i, off (gf m0 2336) i = gf m0 (2336 + i) := fun i ↦ (gf_add m0 2336 i).symm
  refine ⟨gf m0 648, gf m0 1416, gf m0 992, gf m0 1216, gf m0 2312, gf m0 (1808 + 104 * t), u m1 (by decide) (by decide) w0, by rw [oo]; exact u m1 (by decide) (by decide) w1, by rw [oo]; exact u m1 (by decide) (by decide) w2,
    by rw [oo]; exact u m1 (by decide) (by decide) w3, by rw [oo]; exact u m1 (by decide) (by decide) w4, u m2 (Nat.le_refl _) (Nat.le_refl _) u0, u m3 (Nat.le_refl _) (Nat.le_refl _) u1,
    ⟨c.ptr, vec_of hc', hr', in_frame m4 (Nat.le_refl _) (Nat.le_refl _), in_hold hcb hc.le⟩, (weights_in H (weights_keep hd hw hW m5) hW m5).1, u m6 (Nat.le_refl _) (Nat.le_refl _) u2,
    ⟨b.vp, ⟨by rw [Array.length_toList]; exact hv', hs'.values⟩, in_frame m7 (Nat.le_refl _) (Nat.le_refl _), in_hold (b := ⟨b.vp, b.vcap⟩) b1 hs.vcap⟩,
    gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H (by omega), in_frame m1 (Nat.le_refl _) (Nat.le_refl _),
    in_frame m2 (Nat.le_refl _) (Nat.le_refl _), in_frame m3 (Nat.le_refl _) (Nat.le_refl _), in_frame m6 (Nat.le_refl _) (Nat.le_refl _)⟩

end

end

#guard_axioms v_env
#guard_axioms r_env

end ProverAsm.Bus.X64.Products.Two
