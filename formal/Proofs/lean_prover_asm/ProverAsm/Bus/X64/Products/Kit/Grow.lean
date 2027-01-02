module

public import ProverAsm.Bus.X64.Products.Kit.Stage
public import ProverAsm.Bus.X64.Products.Kit.Stops
public import ProverX64V3Clmul.Runtime.StopIn
public import ProverAsm.Bus.X64.Products.Frame
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Transcript.X64Tier.Grown
import NativeProver.Transcript.Bytes
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# Calls on a `Vec` of the frame

- `copy_step`: `memcpy` from a held block into another.
- `vec_step`: `do_reserve_and_handle` for a `Vec` whose header is in the frame.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.RawVec (coreReserveSym ReservePostFor)
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFew)

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {n : Nat} {s0 st : MachineState} {R : MachineState → Prop} {k : Nat}

omit [Host] in
/-- The live blocks after a `Vec` has grown. -/
theorem swap_of {z : Nat} {v v' : VecHdr} (hz : 0 < z) (hpw : LiveDisjoint σ) (heq : σ'.live = v'.block z ++ (v.block z).foldl List.erase σ.live) (b : BitVec 64 × Nat) : b ∈ σ'.live ↔ (b ∈ σ.live ∧ b ∉ v.block z) ∨ b ∈ v'.block z := by
  rw [heq, List.mem_append]
  by_cases hc : v.cap = 0
  · rw [show v.block z = [] by unfold VecHdr.block; exact ite_eq_left hc]
    simp [or_comm]
  · have hpos : 0 < (v.ptr, z * v.cap.toNat).2 := Nat.mul_pos hz (Nat.pos_of_ne_zero fun h0 ↦ hc (BitVec.eq_of_toNat_eq (by simpa using h0)))
    rw [show v.block z = [(v.ptr, z * v.cap.toNat)] by unfold VecHdr.block; exact ite_eq_right hc, List.foldl_cons, List.foldl_nil, ProverAsm.Transcript.X64Tier.mem_erase_iff_of_apart hpw hpos, List.mem_singleton]
    exact or_comm

omit [Host] in
theorem bytes_len (xs : List LeanVM.Parameters.E) : (xs.flatMap LeanVM.Parameters.E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih, NativeProver.Transcript.length_toBytes, List.length_cons]; have : ProverAsm.Statement.Transcript.scalarSize = 24 := rfl; omega

omit [Host] in
/-- Scalars that were copied. -/
theorem es_copy {d d' : DataMem} {a b : BitVec 64} {xs : List LeanVM.Parameters.E} (h : EsAt d a xs) (hb : NoWrap b (24 * xs.length)) (hc : BytesAt d' b (NativeRustcX64.bytesOf d a (24 * xs.length))) : EsAt d' b xs := by
  refine ⟨hb, ?_⟩
  have e : NativeRustcX64.bytesOf d a (24 * xs.length) = xs.flatMap LeanVM.Parameters.E.toBytes := by
    rw [← bytes_len]
    refine List.ext_getElem (by simp [NativeRustcX64.bytesOf]) fun i h1 h2 ↦ ?_
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [h.2 i h2]
    rfl
  exact e ▸ hc

omit [Host] in
/-- Scalars after scalars. -/
theorem es_append {d : DataMem} {a : BitVec 64} {xs ys : List LeanVM.Parameters.E} (h1 : EsAt d a xs) (h2 : EsAt d (a + BitVec.ofNat 64 (24 * xs.length)) ys) (hw : NoWrap a (24 * (xs ++ ys).length)) : EsAt d a (xs ++ ys) := by
  refine ⟨hw, ?_⟩
  rw [List.flatMap_append]
  intro i hi
  by_cases h : i < (xs.flatMap LeanVM.Parameters.E.toBytes).length
  · rw [List.getElem_append_left h]; exact h1.2 i h
  · rw [List.getElem_append_right (by omega)]
    have := h2.2 (i - (xs.flatMap LeanVM.Parameters.E.toBytes).length) (by rw [List.length_append] at hi; omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, ← bytes_len, Nat.add_sub_cancel' (by omega)] at this

/-- **`memcpy`** of `n` bytes from the start of the held block `c` to the offset `o` of the held block `b`. -/
theorem copy_step (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hcpy : MemcpySpec rt Sr) (hSr : Sr + 3184 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines own st.data)
    {b c : BitVec 64 × Nat} (hb : b ∈ own) (hc : c ∈ own) (hne : b ≠ c) {o : Nat} (h0 : 0 < n) (hn : o + n ≤ b.2) (hn' : n ≤ c.2) (hpc : st.pc = Kraken.label! "memcpy") (hdi : reg st.data .rdi = b.1 + BitVec.ofNat 64 o)
    (hsi : reg st.data .rsi = c.1) (hdx : (reg st.data .rdx).toNat = n) (hs : Reaches s0 st)
    (cont : ∀ st', KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines own st'.data → After m0 rw s0 st "memcpy" [] (own.filter (· ∉ [b])) st' →
      BytesAt st'.data.dmem (b.1 + BitVec.ofNat 64 o) (NativeRustcX64.bytesOf st.data.dmem c.1 n) → (∀ i < o, st'.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 i)) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have lb := own_live h hb
  have lc := own_live h hc
  have sb := (own_seen H h hb).part (o := o) (k := n) hn h0
  have sc' : Seen S m0 st.data.dmem (c.1, n) := by
    have := (own_seen H h hc).part (o := 0) (k := n) (by omega) h0
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have nb := lb.2.1
  have hbo : (b.1 + BitVec.ofNat 64 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by have := lb.2.2.2.2.2; omega)
  have inb : ∀ q, InRange (b.1 + BitVec.ofNat 64 o) n q → InRange b.1 b.2 q := fun q hq ↦ by
    have := (inRange_iff sb.noWrap).mp hq
    exact (inRange_iff nb).mpr (by simp only at this; omega)
  have inc : ∀ q, InRange c.1 n q → InRange c.1 c.2 q := fun q hq ↦ Nat.lt_of_lt_of_le hq hn'
  have hst := stack_wrap H h.rsp hSr
  have hdp := H.depth
  have hr8 : rspOf st.data = rspOf m0 - BitVec.ofNat 64 (depth m0 + 8) := h.rsp
  have stk : ∀ q, InRange (rspOf st.data) 8 q → scratchRet m0 S q := fun q hq ↦ by
    have h1 := H.rsp
    have h2 := H.room
    have e : (rspOf st.data).toNat = (rspOf m0).toNat - (depth m0 + 8) := by rw [hr8, H.sub (by omega)]
    have := (inRange_iff (show NoWrap (rspOf st.data) 8 by unfold NoWrap; omega)).mp hq
    exact H.stkR.mpr (by omega)
  refine pure_step H hcpy hSr h hpc (fun hrt hcr ↦ ?_) hs (kp := own.filter (· ∉ [b])) (X := InRange (b.1 + BitVec.ofNat 64 o) n) (V := fun _ ↦ False) (L := []) (fun b hb ↦ (List.mem_filter.mp hb).1) (fun m' hq ↦ ?_)
    (fun q hq ↦ .inr (.inr ⟨b, hb, by simp, inb q hq⟩)) fun st' hq hk ha hall ↦ ?_
  · refine ⟨?_, hrt.1, hcr, Runtime.DataOk.of_inv hrt.2.1 fun q hq ↦ ?_⟩
    · unfold MemcpyPre
      simp only [hdi, hsi, hdx]
      refine ⟨⟨Nat.zero_le _, hrt.1.2.1, fun i hi ↦ ?_⟩, sb.map, sc'.map, sb.noWrap, sc'.noWrap, ?_, ?_⟩
      · rw [show rspOf st.data - BitVec.ofNat 64 0 = rspOf st.data from BitVec.sub_zero _]
        exact h.stk_map H (stk _ (inRange_lt' hi))
      · exact Fragment.apart_of_disjoint h0 h0 sb.noWrap sc'.noWrap fun q h1 h2 ↦ hne (own_eq h hb hc (inb q h1) (inc q h2))
      · refine Fragment.apart_of_disjoint h0 (by decide) sb.noWrap (by have := hrt.1.2.1; unfold NoWrap; omega) fun q h1 h2 ↦ h.own_stk H hb (inb q h1) (stk q h2)
    · unfold CopyMem at hq
      rw [hdi, hdx] at hq
      exact hq.elim (fun hq ↦ (live_byte h.la (h.own.live b hb) (inb q hq)).2) fun hq ↦ hrt.2.2.2.1 q hq
  · obtain ⟨⟨⟨d, ⟨-, -, hsm, hsv⟩, hd⟩, hkd⟩, hdf⟩ := hq
    rw [hdi, hdx] at hsm
    have hsv' : Saved st.data m' := ⟨hsv.1, hkd⟩
    exact ⟨hsv', fun q hq ↦ (hd q fun hx ↦ hq (.inl hx)).trans (hsm q fun hx ↦ hq (.inr hx)), hdf⟩
  · obtain ⟨⟨⟨d, ⟨-, hby, -, -⟩, hd⟩, -⟩, -⟩ := hq
    rw [hdi, hsi, hdx] at hby
    refine cont st' hk ha (fun i hi ↦ ?_) fun i hi ↦ hall b hb _ (inRange_lt' (by omega)) fun hx ↦ ?_
    · have hi' : i < n := by simpa [NativeRustcX64.bytesOf] using hi
      rw [hd _ fun hx ↦ h.own_stk H hb (inb _ (inRange_lt' hi')) (callee_off H h hSr (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)))]
      exact hby i hi
    · have := (inRange_iff sb.noWrap).mp hx
      have e : (b.1 + BitVec.ofNat 64 i).toNat = b.1.toNat + i := toNat_add_ofNat _ _ (by have := lb.2.2.2.2.2; omega)
      simp only at this
      omega

/-- **`do_reserve_and_handle`** for the `Vec` with the header at the word `o` of the frame, with `len` elements of `z` bytes and room for `n` more asked. -/
theorem vec_step (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) {z len o : Nat} (hz : 0 < z) {few : Nat → Prop} (hres : ReserveStopFew AllocAbort few coreReserveSym z 8 rt Sr) (hSr : Sr + 3184 ≤ S) {b : Frame.Buf} {l : List (BitVec 64 × Nat)}
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines (b.block z ++ l) st.data) (hcap : Frame.FW m0 st.data o b.cap) (hptr : Frame.FW m0 st.data (o + 8) b.ptr.toNat) (ho : o + 16 ≤ 3072)
    (hle : len ≤ b.cap) (hfull : b.cap ≤ len + n) (hsmall : few (len + n)) (hpc : st.pc = Kraken.label! coreReserveSym) (hdi : reg st.data .rdi = gf m0 o) (hsi : (reg st.data .rsi).toNat = len)
    (hdx : (reg st.data .rdx).toNat = n) (hcx : (reg st.data .rcx).toNat = 8) (hr8 : (reg st.data .r8).toNat = z) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' (b' : Frame.Buf), KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines (b'.block z ++ l) st'.data → After m0 rw s0 st coreReserveSym [(o, o + 16)] l st' → len + n ≤ b'.cap → z * b'.cap < 2 ^ 63 →
      b'.ptr.toNat % 8 = 0 → Frame.FW m0 st'.data o b'.cap → Frame.FW m0 st'.data (o + 8) b'.ptr.toNat → BytesAt st'.data.dmem b'.ptr (NativeRustcX64.bytesOf st.data.dmem b.ptr (z * len)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hc : b.cap < 2 ^ 64 := hcap.2 ▸ wordOf_lt_pow _ _ 8
  let v : VecHdr := ⟨BitVec.ofNat 64 b.cap, b.ptr⟩
  have hv : v.cap.toNat = b.cap := by show (BitVec.ofNat 64 b.cap).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have hbl : ∀ (w : VecHdr), w.block z = (Frame.Buf.mk w.ptr w.cap.toNat).block z := fun w ↦ by
    unfold VecHdr.block Frame.Buf.block
    have : (w.cap = 0) ↔ w.cap.toNat = 0 := by rw [← BitVec.toNat_inj]; rfl
    simp only [this]
  have hb : v.block z = b.block z := by rw [hbl, hv]
  have hold : ∀ x ∈ v.block z, x ∈ b.block z ++ l := fun x hx ↦ List.mem_append_left _ (hb ▸ hx)
  have hn := List.nodup_append.mp (own_nodup h)
  have w16 : NoWrap (gf m0 o) 16 := gf_wrap H (by omega)
  have hst := stack_wrap H h.rsp hSr
  have i16 : ∀ q, InRange (gf m0 o) 16 q → scratchRet m0 S q := fun q hq ↦ by
    obtain ⟨i, hi, rfl, -, -⟩ := gf_in hq (by omega)
    exact gf_slot H hi
  have r16 : ∀ q, InRange (gf m0 o) 16 q → ¬ scratchRet st.data Sr q := fun q hq ↦ by
    obtain ⟨i, hi, rfl, -, -⟩ := gf_in hq (by omega)
    exact gf_ret H h.rsp hSr hi
  have dis : ∀ x ∈ l, x ∉ v.block z := fun x hx hx' ↦ hn.2.2 x (hb ▸ hx') x hx rfl
  refine callee_step H (Q := ReservePostFor z 8 rt Sr σ' v st.data) (E := AllocAbort) hSr h hpc (fun hrt hcr ↦ ?_) hs (fun st' h1 h2 ↦ .done _ (stop _ (sub_stop (l := coreReserveSym) (by decide +kernel) (by decide +kernel) hs hpc h1 h2)))
    fun m' hq ↦ ?_
  · rw [show st = ⟨st.data, Kraken.label! coreReserveSym⟩ from by rw [← hpc]]
    refine hres σ' v st.data ?_ (by rw [hv, hsi, hdx]; exact hfull) (by rw [hsi, hdx]; exact hsmall)
    have hpw : ∀ x ∈ v.block z, NoWrap x.1 x.2 ∧ 0 < x.2 := fun x hx ↦ ⟨(own_live h (hold x hx)).2.1, (own_live h (hold x hx)).2.2.2.2.1⟩
    refine ⟨hcr, hrt, ?_, ?_, fun x hx ↦ ⟨h.own.live x (hold x hx), (own_live h (hold x hx)).1, (own_live h (hold x hx)).2.1⟩, fun _ ↦ ⟨hcx, hr8⟩, ?_, ?_, ?_⟩
    · rw [hdi]
      refine ⟨hv.symm ▸ hcap, ?_⟩
      have := hptr
      unfold Frame.FW at this
      rwa [gf_add] at this
    · rw [hsi, hv]; exact hle
    · rw [hdi]
      refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ProverAsm.Transcript.X64Tier.VecHdr.block_pairwise v z _⟩⟩⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact w16
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hst
        · exact (hpw r hr).1
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (Nat.succ_pos _) w16 hst fun q h1 h2 ↦ r16 q h1 h2
        · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (hpw r hr).2 w16 (hpw r hr).1 fun q h1 h2 ↦ h.own_stk H (hold r hr) h2 (i16 q h1)
      · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (hpw x hx).2 hst (hpw x hx).1 fun q h1 h2 ↦ h.own_stk H (hold x hx) h2 (callee_off H h hSr h1)
    · rintro q ⟨r, hr, hin⟩
      obtain rfl := List.mem_singleton.mp hr
      rw [hdi] at hin
      exact fun hx ↦ h.stk_rt H (i16 q hin) (.inl hx)
    · rw [hdi]
      exact fun l hl i hi hin ↦ H.rt.2.2.2.2.2 l hl i hi (i16 _ hin)
  · obtain ⟨σ'', v', hp, hraw, hcap', hlt, hal, hblv, hby, hlv, hmv, hno, -, hh, hdf⟩ := hq
    rw [hdi] at hp hraw hno
    rw [hsi] at hcap' hby
    rw [hdx] at hcap'
    have hlive := swap_of hz h.la.2.1 hlv
    have hsrc : ∀ x ∈ v'.block z, ∀ q, InRange x.1 x.2 q → σ'.own q ∨ (st.data.dmem.get? q).isNone ∨ InRegions (v.block z) q := fun x hx q hq ↦ by
      rcases hmv with e | hha
      · exact .inr (.inr ⟨x, e ▸ hx, hq⟩)
      · have := ((hha x hx).2.2 _ hq).1
        rwa [eq_add_off] at this
    have hnew : ∀ x ∈ v'.block z, x ∉ l := fun x hx hx' ↦ by
      have hl := h.own.live x (List.mem_append_right _ hx')
      have hq := inRange_self (a := x.1) (h.la.2.2 x hl).2.2.2.2.1
      have hm := live_byte h.la hl hq
      rcases hsrc x hx _ hq with h1 | h1 | ⟨b', hb', h1⟩
      · exact hm.2 h1
      · exact not_none_of_some hm.1 h1
      · exact dis x hx' (own_eq h (List.mem_append_right _ hx') (hold b' hb') hq h1 ▸ hb')
    have hnd : (v'.block z).Nodup := by unfold VecHdr.block; split <;> simp
    refine ⟨σ'', _, _, fun _ ↦ False, v.block z, v'.block z, v'.block z ++ l, l, [(o, o + 16)], hp, hh, hdf, hlive, hold, fun x hx ↦ ⟨List.mem_append_right _ hx, dis x hx⟩, fun q hq ↦ ?_, fun q hq ho ↦ ?_, fun _ hq ↦ hq, hsrc,
      fun x hx ↦ ?_, List.nodup_append.mpr ⟨hnd, hn.2.1, fun a ha b hb e ↦ hnew a ha (e ▸ hb)⟩, fun st' e hk ha _ ↦ ?_⟩
    · refine hq.elim (fun hq ↦ .inr (.inl ?_)) .inl
      obtain ⟨i, hi, e, h1, h2⟩ := gf_in hq (by omega)
      exact ⟨i, hi, e, _, List.mem_singleton_self _, h1, h2⟩
    · exact hq.resolve_left fun hq ↦ hno q ⟨_, List.mem_singleton_self _, hq⟩ ho
    · exact (List.mem_append.mp hx).elim .inr fun hx ↦ .inl ⟨List.mem_append_right _ hx, dis x hx⟩
    · subst e
      rw [hbl] at hk
      exact cont st' σ'' ⟨v'.ptr, v'.cap.toNat⟩ hk ha hcap' hlt hal hraw.1 (by unfold Frame.FW; rw [gf_add]; exact hraw.2) hby

end

#guard_axioms vec_step
#guard_axioms copy_step

end ProverAsm.Bus.X64.Products.Kit
