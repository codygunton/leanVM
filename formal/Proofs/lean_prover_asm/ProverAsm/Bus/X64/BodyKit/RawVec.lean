module

public import ProverAsm.Bus.X64.BodyKit.Transcript
public import ProverX64V3Clmul.Runtime.GrowOneAbort
import ProverAsm.Runtime.Fragment
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Transcript.X64Tier.Grown
import ProverAsm.Heavy

/-!
# The growth of a `Vec` in the body's frame

The `RawVec` (capacity, address) is at the word `o` of the frame; its block is held: `own = l1 ++ v.block size ++ l2`.

- `calloc_step`: `calloc`, which gives zero bytes.
- `grow_step`: `grow_one`.
- `reserve_vec_step`: `do_reserve_and_handle`, with the contract `ReserveFits`, whose only stop is a refused allocation.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.TranscriptTier (VecHdr BlocksLive NotOwned Moved stackRegion Disjoint)
open ProverAsm.Statement.RawVec ProverX64V3Clmul.Runtime

@[expose] public section

/-- **The contract of `do_reserve_and_handle`'s copy `sym`** for a list that has no room for what comes, and whose new layout is valid: it returns, or the process ends at a failed allocation. -/
def ReserveFits [Host] (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrAbort (Kraken.label! sym) (fun m ↦ ReservePreFor size align true rt S σ h m ∧ h.cap.toNat ≤ (reg m .rsi).toNat + (reg m .rdx).toNat ∧
    size * max (2 * ((reg m .rsi).toNat + (reg m .rdx).toNat)) 8 + 8 ≤ 2 ^ 63) (ReservePostFor size align rt S σ h)

end

public section

section
variable [LocalArea] [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {s0 st : MachineState} {R : MachineState → Prop} {l : Label} {l1 l2 : List (BitVec 64 × Nat)} {v : VecHdr} {size o : Nat}

omit [LocalArea] [Host] in
/-- **The live blocks after a growth**: the new block in place of the old one. -/
theorem live_grown {σ σ' : RtState} {d : DataMem} {h h' : VecHdr} (hla : LiveApart σ d) (hl : ∀ b ∈ h.block size, b ∈ σ.live) (heq : σ'.live = h'.block size ++ (h.block size).foldl List.erase σ.live) (b : BitVec 64 × Nat) :
    b ∈ σ'.live ↔ (b ∈ σ.live ∧ b ∉ h.block size) ∨ b ∈ h'.block size := by
  rw [heq, List.mem_append]
  unfold VecHdr.block at hl ⊢
  by_cases hc : h.cap = 0
  · simp only [hc, ite_true, List.foldl_nil, List.not_mem_nil, not_false_eq_true, and_true]
    exact or_comm
  · simp only [hc, ite_false, List.foldl_cons, List.foldl_nil, List.mem_singleton] at hl ⊢
    rw [ProverAsm.Transcript.X64Tier.mem_erase_iff_of_apart hla.2.1 (hla.2.2 _ (hl _ rfl)).2.2.2.2.1]
    exact or_comm

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **What a growth asks** of a `RawVec` in the frame and its block. -/
theorem vec_args (hSr : Sr + LocalArea.bytes + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' (l1 ++ v.block size ++ l2) st.data) (ho : o + 16 ≤ LocalArea.bytes) :
    BlocksLive σ' st.data.dmem (v.block size) ∧ Disjoint ((gf m0 o, 16) :: stackRegion st.data Sr :: v.block size) ∧ NotOwned σ' [(gf m0 o, 16)] ∧ GotApart (gf m0 o) 16 := by
  have hdp := H.depth
  have hrsp := H.rsp
  have hroom := H.room
  have hold : ∀ b ∈ v.block size, b ∈ l1 ++ v.block size ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  have lv := fun b hb ↦ own_live h (hold b hb)
  have a16 : (gf m0 o, 16) ∈ [(gf m0 o, 16)] := List.mem_singleton_self _
  have gt : ∀ q, InRange (gf m0 o) 16 q → ∃ i, i + 1 ≤ LocalArea.bytes ∧ gf m0 i = q := fun q hq ↦ by
    obtain ⟨i, hi, e, -⟩ := gf_in hq ho
    exact ⟨i, hi, e.symm⟩
  have frm : ∀ q, InRange (gf m0 o) 16 q → Mine S rw (l1 ++ v.block size ++ l2) m0 q ∧ ¬ scratchRet st.data Sr q ∧ scratchRet m0 S q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := gt q hq
    have h5 := H.gf_nat (o := i) (by omega)
    exact ⟨.inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩, gf_ret H h.rsp hSr hi, H.stkR.mpr (by omega)⟩
  have hst : NoWrap (stackRegion st.data Sr).1 (stackRegion st.data Sr).2 := stack_wrap H h.rsp hSr
  have w16 : NoWrap (gf m0 o) 16 := gf_wrap H ho
  refine ⟨fun b hb ↦ ⟨h.own.live b (hold b hb), (lv b hb).1, (lv b hb).2.1⟩, ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ProverAsm.Transcript.X64Tier.VecHdr.block_pairwise v size _⟩⟩⟩, ?_, ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact w16
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hst
    · exact (lv r hr).2.1
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (Nat.succ_pos _) w16 hst fun q h1 h2 ↦ (frm q h1).2.1 h2
    · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (lv r hr).2.2.2.2.1 w16 (lv r hr).2.1 fun q h1 h2 ↦ h.own_stk H (hold r hr) h2 (frm q h1).2.2
  · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (lv b hb).2.2.2.2.1 hst (lv b hb).2.1 fun q h1 h2 ↦ h.own_stk H (hold b hb) h2 (callee_off H h hSr h1)
  · rintro q ⟨r, hr, hin⟩
    obtain rfl := List.mem_singleton.mp hr
    exact fun hx ↦ (h.mine H (by omega) (frm q hin).1).2.1 (.inl hx)
  · exact fun l hl i hi hin ↦ H.rt.2.2.2.2.2 l hl i hi (frm _ hin).2.2

/-- **A call that gives a `Vec` of the frame another block.** -/
theorem grown_vec_step {P : Nat → Prop} {keep : Nat} (hSr : Sr + LocalArea.bytes + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' (l1 ++ v.block size ++ l2) st.data)
    (hpc : st.pc = Kraken.label! l) (hdi : reg st.data .rdi = gf m0 o) (ho : o + 16 ≤ LocalArea.bytes)
    (hrun : RtPre rt Sr σ' st.data → CallRule st.data → Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧ GrownPost size 8 rt Sr σ' v P keep st.data st'.data) ∨ AllocAbort st') st)
    (hr : Reaches s0 st) (stop : ∀ st', Reaches st st' → AllocAbort st' → R st')
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (v' : VecHdr), KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' (l1 ++ v'.block size ++ l2) st'.data → After m0 rw s0 st l [(o, o + 16)] (l1 ++ l2) st' →
      WordAt st'.data.dmem (gf m0 o) 8 v'.cap.toNat → WordAt st'.data.dmem (gf m0 (o + 8)) 8 v'.ptr.toNat → P v'.cap.toNat → size * v'.cap.toNat < 2 ^ 63 → v'.ptr.toNat % 8 = 0 →
      BytesAt st'.data.dmem v'.ptr (bytesOf st.data.dmem v.ptr (size * keep)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine callee_step H hSr h hpc hrun hr (fun st' h1 h2 ↦ .done _ (stop st' h1 h2)) fun m' hq ↦ ?_
  obtain ⟨σ'', v', hp, hraw, hP, hsz, hal, -, hby, hlv, hmv, hno, -, hh, hdf⟩ := hq
  rw [hdi] at hp hraw hno
  have hn := own_nodup h
  have hold : ∀ b ∈ v.block size, b ∈ l1 ++ v.block size ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  have hlive := live_grown h.la (fun b hb ↦ h.own.live b (hold b hb)) hlv
  have hsrc : ∀ b ∈ v'.block size, ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (st.data.dmem.get? q).isNone ∨ InRegions (v.block size) q := fun b hb q hq ↦ by
    rcases hmv with e | hha
    · exact .inr (.inr ⟨b, e ▸ hb, hq⟩)
    · have := ((hha b hb).2.2 _ hq).1
      rwa [eq_add_off] at this
  have hdis : ∀ b ∈ l1 ++ l2, b ∉ v.block size := fun b hb hx ↦ by
    have h1 := List.nodup_append.mp hn
    have h2 := List.nodup_append.mp h1.1
    exact (List.mem_append.mp hb).elim (fun hb ↦ h2.2.2 b hb b hx rfl) fun hb ↦ h1.2.2 b (List.mem_append_right _ hx) b hb rfl
  have hown : ∀ b ∈ l1 ++ l2, b ∈ l1 ++ v.block size ++ l2 := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)
  have hnew : ∀ b ∈ v'.block size, b ∉ l1 ++ l2 := fun b hb hx ↦ by
    have hl := h.own.live b (hown b hx)
    have hq := inRange_self (a := b.1) (h.la.2.2 b hl).2.2.2.2.1
    have hm := live_byte h.la hl hq
    rcases hsrc b hb _ hq with h1 | h1 | ⟨b', hb', h1⟩
    · exact hm.2 h1
    · exact not_none_of_some hm.1 h1
    · exact hdis b hx (own_eq h (hown b hx) (hold b' hb') hq h1 ▸ hb')
  refine ⟨σ'', fun p ↦ InRange (gf m0 o) 16 p ∨ InRegions (v.block size) p, InRegions (v.block size), fun _ ↦ False, v.block size, v'.block size, l1 ++ v'.block size ++ l2, l1 ++ l2, [(o, o + 16)], hp, hh, hdf, hlive, hold,
    fun b hb ↦ ⟨hown b hb, hdis b hb⟩, fun q hq ↦ hq.elim (fun hq ↦ ?_) .inl, fun q hq ho ↦ hq.resolve_left fun hq ↦ hno q ⟨_, List.mem_singleton_self _, hq⟩ ho, fun _ hq ↦ hq, hsrc, fun b hb ↦ ?_, ?_,
    fun st' e hk ha _ ↦ ?_⟩
  · obtain ⟨i, hi, e, h1, h2⟩ := gf_in hq ho
    exact .inr (.inl ⟨i, hi, e, _, List.mem_singleton_self _, h1, h2⟩)
  · rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact .inl ⟨hown b (List.mem_append_left _ hb), hdis b (List.mem_append_left _ hb)⟩
      · exact .inr hb
    · exact .inl ⟨hown b (List.mem_append_right _ hb), hdis b (List.mem_append_right _ hb)⟩
  · have h1 := List.nodup_append.mp hn
    have h2 := List.nodup_append.mp h1.1
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h2.1, ?_, fun a ha b hb e ↦ hnew b hb (List.mem_append_left _ (e ▸ ha))⟩, h1.2.1, fun a ha b hb e ↦ ?_⟩
    · unfold VecHdr.block; split <;> simp
    · rcases List.mem_append.mp ha with ha | ha
      · exact h1.2.2 a (List.mem_append_left _ ha) b hb e
      · exact hnew a ha (List.mem_append_right _ (e ▸ hb))
  · subst e
    refine cont st' σ'' v' hk ha hraw.1 ?_ hP hsz hal hby
    rw [gf_add]
    exact hraw.2

/-- **`calloc(k, 1)`**, of `n` bytes: RAX is null and nothing changed, or a new held block of zero bytes. -/
theorem calloc_step {n : Nat} {own : List (BitVec 64 × Nat)} (hcal : CallocSpec rt Sr) (hSr : Sr + LocalArea.bytes + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! "calloc")
    (hdi : (reg st.data .rdi).toNat * (reg st.data .rsi).toNat = n) (h0 : 0 < n) (hr : Reaches s0 st)
    (null : ∀ (st' : MachineState) (σ'' : RtState), reg st'.data .rax = 0 → Host.refuses → KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' own st'.data → After m0 rw s0 st "calloc" [] own st' → Eventually (step1 Host.exe) R st')
    (cont : ∀ (st' : MachineState) (σ'' : RtState), reg st'.data .rax ≠ 0 → MallocAligned n (reg st'.data .rax) → BytesAt st'.data.dmem (reg st'.data .rax) (List.replicate n 0) →
      KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' ((reg st'.data .rax, n) :: own) st'.data → After m0 rw s0 st "calloc" [] own st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine rt_step H (hcal σ') hSr h hpc (fun h1 h2 ↦ ⟨h1, by omega, h2⟩) hr fun m' ⟨⟨σ'', ⟨hp, hc, hh⟩, hz⟩, hdf⟩ ↦ ?_
  rw [hdi] at hc hz
  have hf : own.filter (· ∉ ([] : List (BitVec 64 × Nat))) = own := List.filter_eq_self.mpr fun _ _ ↦ by simp
  rcases hc with ⟨hx, hlv, why⟩ | ⟨hx, hha, hal, hlv⟩
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [], own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp, fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim,
      fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup h, fun st' e hk ha ↦ ?_⟩
    subst e
    exact null st' σ'' hx why hk (hf ▸ ha)
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [(reg m' .rax, n)], (reg m' .rax, n) :: own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp [or_comm], fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim,
      fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun b hb q hq ↦ ?_, fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ .inr (List.mem_singleton.mpr e)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩,
      cons_nodup hp.2.2.1 hlv (fun c hc ↦ h.own.live c hc) (own_nodup h), fun st' e hk ha ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hb
      have := (hha.2.2 _ hq).1
      rw [eq_add_off] at this
      exact this.imp_right fun hx ↦ .inl (hx.resolve_right id)
    · subst e
      exact cont st' σ'' hx hal (hz hx).2 hk (hf ▸ ha)

/-- **`grow_one`** of the `Vec` at `o`, which is full. -/
theorem grow_step (hg : GrowOneAbortFor l size 8 rt Sr) (hSr : Sr + LocalArea.bytes + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' (l1 ++ v.block size ++ l2) st.data)
    (hpc : st.pc = Kraken.label! l) (hdi : reg st.data .rdi = gf m0 o) (ho : o + 16 ≤ LocalArea.bytes) (hcap : WordAt st.data.dmem (gf m0 o) 8 v.cap.toNat) (hptr : WordAt st.data.dmem (gf m0 (o + 8)) 8 v.ptr.toNat)
    (hfit : GrowFits size v) (hr : Reaches s0 st) (stop : ∀ st', Reaches st st' → AllocAbort st' → R st')
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (v' : VecHdr), KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' (l1 ++ v'.block size ++ l2) st'.data → After m0 rw s0 st l [(o, o + 16)] (l1 ++ l2) st' →
      WordAt st'.data.dmem (gf m0 o) 8 v'.cap.toNat → WordAt st'.data.dmem (gf m0 (o + 8)) 8 v'.ptr.toNat → v'.cap.toNat = max (2 * v.cap.toNat) 4 → size * v'.cap.toNat < 2 ^ 63 → v'.ptr.toNat % 8 = 0 →
      BytesAt st'.data.dmem v'.ptr (bytesOf st.data.dmem v.ptr (size * v.cap.toNat)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨a1, a2, a3, a4⟩ := vec_args H hSr h ho
  refine grown_vec_step (P := fun c ↦ c = max (2 * v.cap.toNat) 4) (keep := v.cap.toNat) H hSr h hpc hdi ho (fun hrt hcr ↦ ?_) hr stop cont
  have := hg σ' v st.data ⟨⟨hcr, hrt, by rw [hdi]; exact ⟨hcap, by rw [gf_add] at hptr; exact hptr⟩, ?_, a1, by rw [hdi]; exact a2, by rw [hdi]; exact a3, by rw [hdi]; exact a4⟩, hfit⟩
  · rwa [← hpc] at this
  · unfold GrowFits at hfit
    have := Nat.mul_le_mul_left size (show v.cap.toNat ≤ max (2 * v.cap.toNat) 4 by omega)
    omega

/-- **`do_reserve_and_handle`** of the `Vec` at `o` of `n` elements, for `k` more. -/
theorem reserve_vec_step {n k : Nat} (hg : ReserveFits l size 8 rt Sr) (hSr : Sr + LocalArea.bytes + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' (l1 ++ v.block size ++ l2) st.data)
    (hpc : st.pc = Kraken.label! l) (hdi : reg st.data .rdi = gf m0 o) (ho : o + 16 ≤ LocalArea.bytes) (hcap : WordAt st.data.dmem (gf m0 o) 8 v.cap.toNat) (hptr : WordAt st.data.dmem (gf m0 (o + 8)) 8 v.ptr.toNat)
    (hsi : (reg st.data .rsi).toNat = n) (hdx : (reg st.data .rdx).toNat = k) (hcx : (reg st.data .rcx).toNat = 8) (h8 : (reg st.data .r8).toNat = size) (hn : n ≤ v.cap.toNat) (hfull : v.cap.toNat ≤ n + k)
    (hfit : size * max (2 * (n + k)) 8 + 8 ≤ 2 ^ 63) (hr : Reaches s0 st) (stop : ∀ st', Reaches st st' → AllocAbort st' → R st')
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (v' : VecHdr), KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' (l1 ++ v'.block size ++ l2) st'.data → After m0 rw s0 st l [(o, o + 16)] (l1 ++ l2) st' →
      WordAt st'.data.dmem (gf m0 o) 8 v'.cap.toNat → WordAt st'.data.dmem (gf m0 (o + 8)) 8 v'.ptr.toNat → n + k ≤ v'.cap.toNat → size * v'.cap.toNat < 2 ^ 63 → v'.ptr.toNat % 8 = 0 →
      BytesAt st'.data.dmem v'.ptr (bytesOf st.data.dmem v.ptr (size * n)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨a1, a2, a3, a4⟩ := vec_args H hSr h ho
  refine grown_vec_step (P := fun c ↦ n + k ≤ c) (keep := n) H hSr h hpc hdi ho (fun hrt hcr ↦ ?_) hr stop cont
  have := hg σ' v st.data ⟨⟨hcr, hrt, by rw [hdi]; exact ⟨hcap, by rw [gf_add] at hptr; exact hptr⟩, by rw [hsi]; exact hn, a1, fun _ ↦ ⟨hcx, h8⟩, by rw [hdi]; exact a2, by rw [hdi]; exact a3, by rw [hdi]; exact a4⟩,
    by rw [hsi, hdx]; exact hfull, by rw [hsi, hdx]; exact hfit⟩
  rw [← hpc] at this
  unfold ReservePostFor at this
  rwa [hsi, hdx] at this

end

end

#guard_axioms grow_step
#guard_axioms reserve_vec_step

end ProverAsm.Bus.X64.BodyKit
