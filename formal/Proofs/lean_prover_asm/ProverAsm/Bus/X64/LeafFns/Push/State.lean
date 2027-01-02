module

public import ProverAsm.Bus.X64.LeafFns.Begin
public import ProverAsm.Bus.X64.LeafFns.AddScan
public import ProverAsm.Bus.X64.LeafFns.Push.Cuts
public import ProverAsm.Bus.X64.LeafFns.Push.Model
import ProverAsm.Contract.Prove.ImageTransform
import ProverAsm.Heavy

/-!
# `leaf::push_terms`: a call, and its state between two cuts

- `pm`: the call; `RO`: a byte that the call only reads;
- `Fx`: what the precondition says of memory; `fx`: from `PushTermsPre`;
- `HdP r`: the ghosts of the header and of the constant, and the terms in the buffer, `r` the model's result so far;
- `start`: the entry cut.
-/

namespace ProverAsm.Bus.X64.LeafFns.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks inRegions_nil inRegions_one vblk leafWord apart_no_byte scratchRet_of_scratch)
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord pushTerms)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt e_usize usize_e term_move)
open ProverAsm.Bus.X64.LeafFns.Add (addTermLabel)
open ProverX64V3Clmul.Bus.LeafPushTerms

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges that the call writes: the header and the constant. -/
def wlP (m : MachineData) : List Blk := [(reg m .rcx, 24), (reg m .r8, 24)]

/-- The call. -/
def pm (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) (gv r0 : List Blk) : Pm := ⟨rt, S, 112, σ, m, wlP m, gv, r0⟩

/-- **A byte that the call only reads.** -/
def RO (z : Pm) (a : BitVec 64) : Prop := (z.m0.dmem.get? a).isSome ∧ ¬ z.Src a ∧ ¬ z.Wr a ∧ ¬ scratchRet z.m0 z.S a

/-- **What the precondition says of memory.** -/
structure Fx [Kraken.Labels] (z : Pm) (inputs : BitVec 64 → Prop) : Prop where
  ok : z.Ok
  w : ∀ a, InRange (reg z.m0 .rsi) 24 a → RO z a
  c : ∀ a, inputs a → (z.m0.dmem.get? a).isSome → RO z a
  ro : ∀ r ∈ pushTermsRodata, ∀ a, InRange r.1 r.2 a → RO z a

/-- A coordinate's tag. -/
def tagC : Coord → Nat
  | .const _ => 0
  | .col _ => 1
  | .scaled _ _ => 2
  | .prod _ _ _ => 3
  | .index => 4
  | .publicCol _ => 5
  | .sum _ => 6

/-- **The header's and the constant's ghosts**, and the terms in the buffer. -/
structure HdP (r : Array Term × E) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  len : g 33 = BitVec.ofNat 64 r.1.size
  le : r.1.size ≤ (g 30).toNat
  lt : (g 30).toNat < 2 ^ 63
  ne : g 40 ≠ 0
  al : (g 40).toNat % 8 = 0
  k : ∀ l < 3, g (53 + l) = BitVec.ofNat 64 (limbW r.2 l)
  arr : Arr d (g 40) r.1

/-- The buffer's block. -/
def blG (g : Nat → BitVec 64) : List Blk := vblk (g 40) 48 (g 30).toNat

/-- Where the function ends: the model's result `r`, in the buffer that took the place of `gv`. -/
def Done [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) (gv : List Blk)
    (r : Array Term × E) (st1 : MachineState) : Prop :=
  (st1.pc = retOf m ∧ rspOf st1.data = rspOf m + 8#64 ∧ ∃ σ2 came, Eff rt S σ σ2 (InRegions (wlP m)) gv came m st1.data ∧
    ∃ tp' cap', came = vblk tp' 48 cap' ∧ TermsAt st1.data.dmem (reg m .rcx) tp' r.1 ∧ UsizeAt st1.data.dmem (reg m .rcx) cap' ∧
      BytesAt st1.data.dmem (reg m .r8) r.2.toBytes) ∨ Stp st1

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ : RtState} {m : MachineData} {gv r0 : List Blk}
  {c : Coord} {w : E} {pub : Nat} {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop}

theorem tag_lt (c : Coord) : tagC c < 7 := by cases c <;> simp [tagC]

theorem csize_eq (c : Coord) : csize c = sz (tagC c) := by cases c <;> rfl

theorem sz_le (t : Nat) : 8 ≤ sz t ∧ sz t ≤ 32 := by unfold sz; split <;> decide

theorem tag_word {d : DataMem} {a : BitVec 64} (h : TCoordAt d a c) : UsizeAt d a (tagC c) := by
  cases c with
  | index => exact h
  | _ => exact h.1

theorem off_byte {S n : Nat} {b a : BitVec 64} (hs : StackOk m S) (h : OffStack m S b n) (ha : InRange b n a) : ¬ scratchRet m S a := fun h' ↦ by
  refine apart_no_byte (b := (b, n)) (b' := (rspOf m - BitVec.ofNat 64 S, S + 8)) h.1 ?_ h.2 ha h'
  have h1 := hs.1
  have h2 := hs.2.1
  show (rspOf m - BitVec.ofNat 64 S).toNat + (S + 8) ≤ 2 ^ 64
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h1]
  omega

theorem notNone {o : Option UInt8} (h : o.isSome = true) : ¬ o.isNone = true := by cases o <;> simp_all

theorem buf_mem {p : BitVec 64} {n c : Nat} {a : BitVec 64} (h : InRange p (n * c) a) : InRegions (vblk p n c) a := by
  unfold vblk
  split
  · rename_i h0
    subst h0
    unfold InRange at h
    omega
  · exact ⟨_, List.mem_singleton_self _, h⟩

theorem mem_buf {p : BitVec 64} {n c : Nat} {a : BitVec 64} (h : InRegions (vblk p n c) a) : InRange p (n * c) a := by
  obtain ⟨b, hb, h⟩ := h
  unfold vblk at hb
  split at hb
  · exact absurd hb List.not_mem_nil
  · obtain rfl := List.mem_singleton.mp hb
    exact h

/-- Three words' bytes. -/
theorem mapped24 {d : DataMem} {a : BitVec 64} {u v x : Nat} (h0 : UsizeAt d a u) (h1 : UsizeAt d (off a 8) v) (h2 : UsizeAt d (off a 16) x) :
    Mapped d a 24 := fun i hi ↦ by
  rcases Nat.lt_or_ge i 8 with h | h
  · exact UsizeAt.mapped' h0 h
  rcases Nat.lt_or_ge i 16 with h' | h'
  · exact field_mapped h h' fun j hj ↦ UsizeAt.mapped' h1 hj
  · exact field_mapped h' (by omega) fun j hj ↦ UsizeAt.mapped' h2 hj

theorem mappedE {d : DataMem} {a : BitVec 64} {x : E} (h : BytesAt d a x.toBytes) : Mapped d a 24 := fun i hi ↦ by
  rw [h i (by rw [eBytes_length]; exact hi)]; rfl

/-- **From the precondition.** -/
theorem fx (h : PushTermsPre rt S σ c w pub ts kc tp cap inputs m) (hS : 112 ≤ S) : ∃ r0, Fx (pm rt (S + 112 * c.height) σ m (vblk tp 48 cap) r0) inputs := by
  obtain ⟨hcall, hrt, hc, hcn, hin, hw, -, -, ht, hcap, hlive, hk, htab, hjt, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h
  obtain ⟨⟨cp, v0, v1, v2, -⟩, -⟩ := ht
  have hV := mapped24 v0 v1 v2
  have byte : ∀ r ∈ [(reg m .rcx, 24), (reg m .rsi, 24), (reg m .r8, 24)] ++ bufBlock tp 48 cap, ∀ a, InRange r.1 r.2 a →
      ¬ scratchRet m (S + 112 * c.height) a ∧ ¬ σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := fun r hr a ha ↦ by
    obtain ⟨g1, g2, g3⟩ := h1 r hr
    refine ⟨off_byte hrt.1 g1 ha, ?_, fun l hl i hi e ↦ g3 l hl i hi (e ▸ ha)⟩
    obtain ⟨i, hi, rfl⟩ := range_offset ha
    exact g2 i hi
  have gvO : ∀ a, InRegions (vblk tp 48 cap) a → ¬ scratchRet m (S + 112 * c.height) a := fun a ⟨b, hb, ha⟩ ↦
    (byte b (List.mem_append_right _ hb) a ha).1
  -- the written and the read ranges against the buffer, and against each other
  have pw := List.pairwise_append.mp h2
  have noBuf : ∀ r ∈ [(reg m .rcx, 24), (reg m .rsi, 24), (reg m .r8, 24)], ∀ a, InRange r.1 r.2 a → ¬ InRegions (vblk tp 48 cap) a :=
    fun r hr a ha ⟨b, hb, hx⟩ ↦ apart_no_byte (h1 r (List.mem_append_left _ hr)).1.1 (h1 b (List.mem_append_right _ hb)).1.1 (pw.2.2 r hr b hb) ha hx
  have hp := pw.1
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
  obtain ⟨⟨pcs, pck⟩, psk, -⟩ := hp
  have nw : ∀ r ∈ [(reg m .rcx, 24), (reg m .rsi, 24), (reg m .r8, 24)], NoWrap r.1 r.2 := fun r hr ↦ (h1 r (List.mem_append_left _ hr)).1.1
  have hsc : ∀ {a}, scratch m (S + 112 * c.height) a → scratchRet m (S + 112 * c.height) a := scratchRet_of_scratch
  have live : ∃ r0, σ.live.Perm (vblk tp 48 cap ++ r0) := by
    rcases Nat.eq_zero_or_pos cap with h0 | h0
    · subst h0
      exact ⟨σ.live, .rfl⟩
    · rw [vblk_pos h0]
      exact ⟨_, List.perm_cons_erase (hlive.resolve_left (by omega))⟩
  obtain ⟨r0, hl⟩ := live
  have wls : ∀ a, InRegions (wlP m) a → (InRange (reg m .rcx) 24 a ∨ InRange (reg m .r8) 24 a) := fun a ⟨b, hb, ha⟩ ↦ by
    simp only [wlP, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .inl ha
    · exact .inr ha
  refine ⟨r0, ⟨hrt, (by omega : 112 ≤ S + 112 * c.height), hcall.df, base_align (F := 112) hrt.1 (by omega) hcall.align (by decide), hl, fun a ha ↦ ?_, gvO⟩, fun a ha ↦ ?_,
    fun a ha hm ↦ ?_, fun r hr a ha ↦ ?_⟩
  · have hr : ∃ r ∈ [(reg m .rcx, 24), (reg m .rsi, 24), (reg m .r8, 24)], InRange r.1 r.2 a ∧ (m.dmem.get? a).isSome := by
      rcases wls a ha with h | h
      · obtain ⟨i, hi, rfl⟩ := range_offset h
        exact ⟨_, .head _, h, hV i hi⟩
      · obtain ⟨i, hi, rfl⟩ := range_offset h
        exact ⟨_, .tail _ (.tail _ (.head _)), h, mappedE hk i hi⟩
    obtain ⟨r, hr, hx, hs⟩ := hr
    obtain ⟨b1, b2, b3⟩ := byte r (List.mem_append_left _ hr) a hx
    exact ⟨hs, fun h ↦ h.elim b2 fun h ↦ h.elim (notNone hs) (noBuf r hr a hx), b1, b3⟩
  · obtain ⟨b1, b2, -⟩ := byte (reg m .rsi, 24) (.tail _ (.head _)) a ha
    have hs : (m.dmem.get? a).isSome := by
      obtain ⟨i, hi, rfl⟩ := range_offset ha
      exact mappedE hw i hi
    refine ⟨hs, fun h ↦ h.elim b2 fun h ↦ h.elim (notNone hs) (noBuf _ (.tail _ (.head _)) a ha), fun h ↦ h.elim (fun h ↦ b1 (hsc h)) fun h ↦ ?_, b1⟩
    rcases wls a h with h | h
    · exact apart_no_byte (b := (reg m .rcx, 24)) (b' := (reg m .rsi, 24)) (nw _ (.head _)) (nw _ (.tail _ (.head _))) pcs h ha
    · exact apart_no_byte (b := (reg m .rsi, 24)) (b' := (reg m .r8, 24)) (nw _ (.tail _ (.head _))) (nw _ (.tail _ (.tail _ (.head _)))) psk ha h
  · obtain ⟨b1, b2, b3, b4, b5⟩ := h5 a ha
    exact ⟨hm, fun h ↦ h.elim b1 fun h ↦ h.elim (notNone hm) fun h ↦ b5 (mem_buf h), fun h ↦ h.elim (fun h ↦ b2 (hsc h)) fun h ↦ (wls a h).elim b3 b4, b2⟩
  · obtain ⟨g1, g2, -⟩ := h3 r hr
    have hs : (m.dmem.get? a).isSome := by
      obtain ⟨i, hi, rfl⟩ := range_offset ha
      simp only [pushTermsRodata, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · show (m.dmem.get? ((Kraken.label! pushTermsTable.1).toBitVec + _)).isSome
        rw [htab.1 i hi]; rfl
      · exact hjt.1 i hi
    have off : ∀ r' ∈ [(reg m .rcx, 24), (reg m .rsi, 24), (reg m .r8, 24)] ++ bufBlock tp 48 cap, ¬ InRange r'.1 r'.2 a := fun r' hr' hx ↦
      apart_no_byte g1.1 (h1 r' hr').1.1 (h4 r hr r' hr') ha hx
    refine ⟨hs, fun h ↦ h.elim (fun h ↦ ?_) fun h ↦ h.elim (notNone hs) fun ⟨b, hb, hx⟩ ↦ off b (List.mem_append_right _ hb) hx,
      fun h ↦ h.elim (fun h ↦ off_byte hrt.1 g1 ha (hsc h)) fun h ↦ (wls a h).elim (off _ (.head _)) (off (reg m .r8, 24) (.tail _ (.tail _ (.head _)))), off_byte hrt.1 g1 ha⟩
    obtain ⟨i, hi, rfl⟩ := range_offset ha
    exact g2 i hi h

/-! ## Between the cuts -/

variable {z : Pm} {bl op : List Blk} {P : DataMem → Prop} {σ1 : RtState} {d : MachineData}

theorem same (H : HeldO z bl op P σ1 d) {a : BitVec 64} (h : RO z a) : d.dmem.get? a = z.m0.dmem.get? a := H.same h.2.1 h.2.2.1

/-- **Terms in a buffer** of a memory that keeps its bytes. -/
theorem arr_keep {d d' : DataMem} (hle : ts.size ≤ cap) (ha : Arr d tp ts) (hs : ∀ a, InRegions (vblk tp 48 cap) a → d'.get? a = d.get? a) :
    Arr d' tp ts := fun i hi ↦ term_move (ha i hi) fun o ho ↦ by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine hs _ (buf_mem (inRange_base ?_))
  have : 48 * i + 48 ≤ 48 * cap := by omega
  omega

theorem terms_arr {d : DataMem} {a : BitVec 64} (h : TermsAt d a tp ts) (hc : UsizeAt d a cap) : ts.size ≤ cap ∧ cap < 2 ^ 63 ∧ tp ≠ 0 ∧ tp.toNat % 8 = 0 ∧
    UsizeAt d (off a 8) tp.toNat ∧ UsizeAt d (off a 16) ts.size ∧ Arr d tp ts := by
  obtain ⟨⟨cap', u0, u1, u2, v1, v2, v3, v4⟩, ha⟩ := h
  obtain rfl : cap' = cap := usize_unique' u0 hc
  exact ⟨v1, v2, v3, v4, u1, u2, ha⟩

/-- The regions of a cut. -/
theorem regs_at {t i ret : Nat} {rg : List (Reg64 × Sym)} {bl : (Nat → BitVec 64) → List Blk} {P : (Nat → BitVec 64) → DataMem → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtO (pm rt S σ m gv r0) k 7 [1, 2] (mk t i ret rg) bl P g st) :
    let R := (mk t i ret rg).regions g
    R[1]? = some (reg m .rcx, 24) ∧ R[2]? = some (reg m .r8, 24) ∧ R[3]? = some (reg m .rsi, 24) ∧ R[4]? = some (reg m .rdi, sz t) := by
  have e : ∀ r : Reg64, g r.idx = reg m r := hA.fixed.regs
  refine ⟨?_, ?_, ?_, ?_⟩
  · show some (g Reg64.rcx.idx, 24) = _; rw [e]
  · show some (g Reg64.r8.idx, 24) = _; rw [e]
  · show some (g Reg64.rsi.idx, 24) = _; rw [e]
  · show some (g Reg64.rdi.idx, sz t) = _; rw [e]

/-- **`w`'s limbs**, as an arm loads them. -/
theorem w_loads (F : Fx (pm rt S σ m gv r0) inputs) (hw : BytesAt m.dmem (reg m .rsi) w.toBytes) {bl op : List Blk} {P : DataMem → Prop} {σ1 : RtState} {d : MachineData}
    (H : HeldO (pm rt S σ m gv r0) bl op P σ1 d) {env : Env} (he : env.mem0 = d.dmem) (hb : env.base 3 = reg m .rsi) :
    ∀ l < 3, (Sym.load 3 (8 * l) 8).eval env = BitVec.ofNat 64 (limbW w l) := fun l hl ↦ by
  refine ProverAsm.Bus.X64.LayoutOf.DyingNext.load_usize (e_usize (x := w) ?_ hl)
  rw [he, hb]
  intro i hi
  exact (same H (F.w (reg m .rsi + BitVec.ofNat 64 i) (inRange_base (by rw [eBytes_length] at hi; exact hi)))).trans (hw i hi)

end

#guard_axioms fx
#guard_axioms w_loads

end ProverAsm.Bus.X64.LeafFns.Push
