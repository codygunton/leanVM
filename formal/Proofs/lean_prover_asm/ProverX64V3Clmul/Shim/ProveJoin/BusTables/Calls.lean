module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Forms
public import ProverAsm.Bus.X64.BodyKit.Callee
import ProverX64V3Clmul.Runtime.AllocAbortOf
import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
import ProverAsm.Runtime.Fragment
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Room
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The calls of `powers` and of `scaled`

- `regions_ro`: what such a callee asks of its regions: one range of the frame that it writes, and what it reads in the frame, in held blocks and in read-only data.
- `scaled_step`, `powers_step`: the calls. The result's buffers are new held blocks.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Contract.Bus.TableInputs
open ProverAsm.Model.Bus.Balance (BusForm)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4000

@[expose] public section

/-- A byte of the frame or of a held block. -/
def Ours (m0 : MachineData) (own : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop := (∃ o < 2888, q = fr m0 o) ∨ InRegions own q

/-- A range that a callee reads, off the one that it writes. -/
def Reads (m0 : MachineData) (own : List (BitVec 64 × Nat)) (w : BitVec 64 × Nat) (r : BitVec 64 × Nat) : Prop := 0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → Ours m0 own q ∧ ¬ InRange w.1 w.2 q

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop} {m : MachineData} {ts : List (BitVec 64 × Nat)}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- The bytes of a range of the frame. -/
theorem frame_range {o n : Nat} (ho : o + n ≤ 2888) (h0 : 0 < n) : NoWrap (fr m0 o) n ∧ ∀ q, InRange (fr m0 o) n q → ∃ o' < 2888, q = fr m0 o' ∧ o ≤ o' ∧ o' < o + n := by
  have h1 := H.rsp
  have h2 := H.wide
  have fn := H.xgf_nat (o := o) (by omega)
  have w : NoWrap (fr m0 o) n := by unfold NoWrap; omega
  refine ⟨w, fun q hq ↦ ?_⟩
  have := (inRange_iff w).mp hq
  refine ⟨o + (q.toNat - (fr m0 o).toNat), by omega, ?_, by omega, by omega⟩
  rw [fr_add]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A range of the frame that a callee reads. -/
theorem reads_frame {o n o' n' : Nat} (ho : o + n ≤ 2888) (h0 : 0 < n) (ho' : o' + n' ≤ 2888) (h0' : 0 < n') (hd : o + n ≤ o' ∨ o' + n' ≤ o) : Reads m0 own (fr m0 o', n') (fr m0 o, n) := by
  obtain ⟨w, hq⟩ := frame_range H ho h0
  obtain ⟨w', hq'⟩ := frame_range H ho' h0'
  refine ⟨h0, w, fun q hx ↦ ?_⟩
  obtain ⟨i, hi, e, h1, h2⟩ := hq q hx
  refine ⟨.inl ⟨i, hi, e⟩, fun hy ↦ ?_⟩
  obtain ⟨j, hj, e', h3, h4⟩ := hq' q hy
  have e1 := H.xgf_nat (o := i) (by omega)
  have e2 := H.xgf_nat (o := j) (by omega)
  rw [← e] at e1
  rw [← e', e1] at e2
  omega

/-- A part of a held block that a callee reads. -/
theorem reads_own {f : Nat} (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) {o' n' : Nat} (ho' : o' + n' ≤ 2888) (h0' : 0 < n') {r b : BitVec 64 × Nat} (hb : b ∈ own) (h0 : 0 < r.2) (hw : NoWrap r.1 r.2) (hr : ∀ q, InRange r.1 r.2 q → InRange b.1 b.2 q) :
    Reads m0 own (fr m0 o', n') r := ⟨h0, hw, fun q hq ↦ ⟨.inr ⟨b, hb, hr q hq⟩, fun hx ↦ by
  obtain ⟨j, hj, e, -⟩ := (frame_range H ho' h0').2 q hx
  exact h.own_stk H hb (hr q hq) (e ▸ H.xslot_stk (by omega))⟩⟩

/-- **The regions of a callee** that writes one range of the frame. -/
theorem regions_ro (hSr : Sr + 2888 + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own m) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 ts) (hG : ∀ r ∈ ts, 0 < r.2 ∧ GotApart r.1 r.2)
    {o n : Nat} (ho : o + n ≤ 2888) (h0 : 0 < n) {L : List (BitVec 64 × Nat)} (hL : ∀ r ∈ L, Reads m0 own (fr m0 o, n) r) : RegionsRo σ' m Sr [(fr m0 o, n)] (L ++ ts) := by
  have h1 := H.rsp
  have h2 := H.wide
  have ours : ∀ q, Ours m0 own q → Mine S rw own m0 q ∧ ¬ scratchRet m Sr q := fun q hq ↦ by
    rcases hq with ⟨i, hi, rfl⟩ | ⟨b, hb, hq⟩
    · have h4 := H.xgf_nat (o := i) (by omega)
      refine ⟨.inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩, fun hx ↦ ?_⟩
      have e : (rspOf m).toNat = (rspOf m0).toNat - 2944 := by rw [h.rsp, H.sub (by omega)]
      unfold scratchRet at hx
      have := (inRange_iff (show (_ : BitVec 64).toNat + _ ≤ 2 ^ 64 by rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).mp hx
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      omega
    · exact ⟨.inr (.inr ⟨b, hb, hq⟩), fun hx ↦ h.own_stk H hb hq (stk_ret H (h.callee_ret H (by omega) (by omega) hx))⟩
  -- a region of the call's own memory
  have good : ∀ r : BitVec 64 × Nat, 0 < r.2 → NoWrap r.1 r.2 → (∀ q, InRange r.1 r.2 q → Ours m0 own q) → OffStack m Sr r.1 r.2 ∧ (∀ i < r.2, ¬ σ'.own (off r.1 i)) ∧ GotApart r.1 r.2 := fun r h3 hw hq ↦ by
    have hl : Lent S Sr rw own m0 m [r] := fun r' hr' ↦ by
      obtain rfl := List.mem_singleton.mp hr'
      exact ⟨hw, fun q hx ↦ ours q (hq q hx)⟩
    have now := fun q hx ↦ hl.now H h (by omega) (q := q) ⟨r, List.mem_singleton.mpr rfl, hx⟩
    exact ⟨offStack_of H h (by omega) (by omega) hw (fun q hx ↦ (now q hx).2.2.2.1) (by omega), fun i hi ↦ (now _ (inRange_lt' hi)).1, fun l hl i hi hx ↦ (now _ hx).2.2.2.2.2 l hl i hi rfl⟩
  obtain ⟨wf, hf⟩ := frame_range H ho h0
  refine ⟨⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, fun t ht ↦ ?_, fun t ht r hr ↦ ?_⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact good _ h0 wf fun q hq ↦ by obtain ⟨i, hi, e, -⟩ := hf q hq; exact .inl ⟨i, hi, e⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact good t (hL t ht).1 (hL t ht).2.1 fun q hq ↦ ((hL t ht).2.2 q hq).1
    · exact ⟨Ro.offStack H h (by omega) (by omega) ht, fun i hi ↦ (Ro.now H h ⟨t, ht, inRange_lt' hi⟩).2.2.1, (hG t ht).2⟩
  · obtain rfl := List.mem_singleton.mp hr
    rcases List.mem_append.mp ht with ht | ht
    · exact Fragment.apart_of_disjoint (hL t ht).1 h0 (hL t ht).2.1 wf fun q hq hq' ↦ ((hL t ht).2.2 q hq).2 hq'
    · refine Fragment.apart_of_disjoint (hG t ht).1 h0 (Ro.off t ht).1 wf fun q hq hq' ↦ ?_
      obtain ⟨i, hi, e, -⟩ := hf q hq'
      exact (Ro.now H h ⟨t, ht, hq⟩).2.2.2.2.2 (e ▸ H.xslot_stk (by omega))

omit H in
/-- The blocks of a runtime are each once in its list. -/
theorem live_nodup {σ : RtState} {d : DataMem} (h : LiveApart σ d) : σ.live.Nodup :=
  List.Pairwise.imp_of_mem (fun {b b'} hb _ hap e ↦ by
    subst e
    have := (h.2.2 b hb).2.2.2.2.1
    unfold Apart at hap
    omega) h.2.1

omit H in
theorem held_reads {p : BitVec 64} {n : Nat} {b : BitVec 64 × Nat} (hw : NoWrap b.1 b.2) (he : b.1 = p) (hn : n ≤ b.2) (h0 : 0 < n) : NoWrap p n ∧ ∀ q, InRange p n q → InRange b.1 b.2 q := by
  subst he
  have := inRange_part (o := 0) hw (by omega) h0
  rwa [BitVec.add_zero] at this

/-- **`scaled`**: the form at RSI times the weight at 848 of the frame, into the nine words at 1344. -/
theorem scaled_step (hsc : ScaledSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! scaledLabel) (hs : Reaches s0 st)
    (stop : ∀ st', Reaches st st' → Runtime.AllocAbort st' → R st') (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 (ProverAsm.Statement.tableRegions scaledTables)) (hT : ProverAsm.Statement.TablesAt m0 S scaledTables) (hA : (addrOf ".LCPI334_0").toNat % 16 = 0)
    (hG : ∀ r ∈ ProverAsm.Statement.tableRegions scaledTables, 0 < r.2 ∧ GotApart r.1 r.2) {f : BusForm} {w : E} {fa cp pp : BitVec 64} (r1 : reg st.data .rdi = fr m0 1344) (r2 : reg st.data .rsi = fa) (r3 : reg st.data .rdx = fr m0 848)
    (hfa : ∃ b ∈ own, ∀ q, InRange fa 72 q → InRange b.1 b.2 q) (wfa : NoWrap fa 72) (FA : FormAt st.data.dmem fa cp pp f) (hcp : Held own cp (24 * f.coeffs.size)) (hpp : Held own pp (40 * f.prods.length))
    (hw : EsAt st.data.dmem (fr m0 848) [w]) (h0 : 0 < f.coeffs.size)
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (cp' pp' : BitVec 64), KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' (formBlocks cp' f.coeffs.size pp' f.prods.length ++ own) st'.data →
      After m0 rw s0 st scaledLabel [(1344, 1416)] own st' → FrWords m0 st'.data.dmem 1344 (formWords f.coeffs.size cp' f.prods.length pp' f.prods.length (scaledForm f w).constant) → FormData st'.data.dmem f.prods.length cp' pp' (scaledForm f w) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have ro : RegionsRo σ' st.data Sr [(fr m0 1344, 72)] (scaledReads st.data cp pp f ++ ProverAsm.Statement.tableRegions scaledTables) := by
    refine regions_ro H hSr h Ro hG (by omega) (by omega) fun r hr ↦ ?_
    have buf : ∀ {p : BitVec 64} {n : Nat}, Held own p n → r ∈ bufBlock p n → Reads m0 own (fr m0 1344, 72) r := fun {p n} hh hr ↦ by
      unfold bufBlock at hr
      split at hr
      · exact absurd hr List.not_mem_nil
      · rename_i hn
        obtain rfl := List.mem_singleton.mp hr
        obtain ⟨b, hb, he, hle⟩ := hh.resolve_left hn
        obtain ⟨h1, h2⟩ := held_reads (own_live h hb).2.1 he hle (Nat.pos_of_ne_zero hn)
        exact reads_own H h (by omega) (by omega) hb (Nat.pos_of_ne_zero hn) h1 h2
    unfold scaledReads at hr
    rw [r2, r3] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨b, hb, hq⟩ := hfa
      exact reads_own H h (by omega) (by omega) hb (show 0 < 72 by omega) wfa hq
    rcases List.mem_cons.mp hr with rfl | hr
    · exact reads_frame H (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
    · exact (List.mem_append.mp hr).elim (buf hcp) (buf hpp)
  obtain ⟨wr, hrng⟩ := frame_range H (o := 1344) (n := 72) (by omega) (by omega)
  have frx : ∀ q, InRange (fr m0 1344) 72 q → scratchRet m0 S q := fun q hq ↦ by obtain ⟨o, ho, rfl, -⟩ := hrng q hq; exact H.xslot_stk (by omega)
  refine callee_step H (Q := ScaledPost rt Sr σ' f w st.data) (E := Runtime.AllocAbort) hSr h hpc (fun hp hc ↦ ?_) hs (fun st' hr' he ↦ .done _ (stop st' hr' he)) fun m' hq ↦ ?_
  · have := hsc σ' f w cp pp st.data ⟨hp, hc, fun i hi ↦ ?_, by rw [r2]; exact FA, by rw [r3]; exact hw, Ro.tablesAt H h (by omega) (by omega) hT, hA, by rw [r1]; exact ro⟩
    · rw [← hpc] at this
      exact this.mono fun _ h ↦ h.imp_right fun h ↦ Runtime.AllocAbort.of_stop h.2
    · rw [r1]
      exact h.stk_map H (frx _ (inRange_lt' hi))
  · obtain ⟨σ'', cp', pp', hp, hgift, hh, hdf, ⟨⟨hv1, hes⟩, ⟨hv2, hps⟩, hco⟩, hu1, hu2, hlv, hf1, hf2, hz⟩ := hq
    rw [r1] at hp hv1 hv2 hco hu1 hu2
    have hbc : bufBlock cp' (24 * f.coeffs.size) = [(cp', 24 * f.coeffs.size)] := ite_eq_right (by omega)
    have hbp : bufBlock pp' (40 * f.prods.length) = prodBlock pp' f.prods.length := by
      unfold bufBlock prodBlock
      by_cases h0 : f.prods.length = 0
      · rw [ite_eq_left h0, ite_eq_left (by omega)]
      · rw [ite_eq_right h0, ite_eq_right (by omega)]
    rw [hbc, hbp] at hlv
    have hnd := live_nodup hp.2.2.1
    rw [hlv] at hnd
    have pm : (prodBlock pp' f.prods.length ++ [(cp', 24 * f.coeffs.size)]).Perm (formBlocks cp' f.coeffs.size pp' f.prods.length) := List.perm_append_singleton _ _
    obtain ⟨nd1, -, nd2⟩ := List.nodup_append.mp hnd
    refine ⟨σ'', _, _, fun _ ↦ False, [], formBlocks cp' f.coeffs.size pp' f.prods.length, formBlocks cp' f.coeffs.size pp' f.prods.length ++ own, own, [(1344, 1416)], hp, hh, hdf, fun b ↦ ?_, fun _ hb ↦ absurd hb List.not_mem_nil,
      fun b hb ↦ ⟨hb, List.not_mem_nil⟩, fun q hq ↦ .inr (.inl ?_), fun q hq hx ↦ ?_, fun _ hx ↦ hx.elim, fun b hb q hq ↦ ?_, fun b hb ↦ (List.mem_append.mp hb).symm.imp (fun hb ↦ ⟨hb, List.not_mem_nil⟩) id, ?_, fun st' e hk ha _ ↦ ?_⟩
    · rw [hlv, List.mem_append, pm.mem_iff]
      simp only [List.not_mem_nil, not_false_eq_true, and_true]
      exact or_comm
    · obtain ⟨o, ho, e, h1, h2⟩ := hrng q hq
      exact ⟨o, ho, e, _, List.mem_singleton.mpr rfl, h1, h2⟩
    · have hst := frx q hq
      exact ((hgift q hx).elim (fun hx ↦ h.stk_rt H hst (.inl hx)) fun hx ↦ ProverAsm.Runtime.not_none_of_some (h.stk_map H hst) hx).elim
    · have key : ∀ {p : BitVec 64} {n : Nat}, Fresh Sr σ' σ'' st.data m' p n → InRange p n q → σ'.own q ∨ (st.data.dmem.get? q).isNone ∨ InRegions [] q := fun {p n} hfr hq ↦ by
        have := (hfr.1.2.2 _ hq).1
        rw [eq_add_off] at this
        exact this.imp_right fun hx ↦ .inl (hx.resolve_right id)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact key (hf1.resolve_left (by omega)) hq
      · obtain ⟨hn, rfl⟩ := mem_prodBlock hb
        exact key (hf2.resolve_left hn) hq
    · refine List.nodup_append.mpr ⟨pm.nodup_iff.mp nd1, own_nodup h, fun b hb c hc ↦ nd2 b (pm.mem_iff.mpr hb) c (h.own.live c hc)⟩
    · subst e
      obtain ⟨c1, a1, a2, a3, -, -, a4, a5⟩ := hv1
      obtain ⟨c2, b1, b2, b3, -, -, b4, b5⟩ := hv2
      have k2 : (scaledForm f w).prods.length = f.prods.length := List.length_map _
      have k1 : (scaledForm f w).coeffs.toList.length = f.coeffs.size := by rw [Array.length_toList]; exact Array.size_map
      have word : ∀ {a : BitVec 64} {v : Nat}, UsizeAt st'.data.dmem a v → WordAt st'.data.dmem a 8 (BitVec.ofNat 64 v).toNat := fun {a v} hu ↦ by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1]
        exact ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hu
      have at' : ∀ o, off (fr m0 1344) o = fr m0 (1344 + o) := fun o ↦ (fr_add m0 1344 o).symm
      have cw := const_limbs (by rw [at']; exact (frame_range H (o := 1344 + 48) (n := 24) (by omega) (by omega)).1) hco
      have at2' : ∀ a b, off (off (fr m0 1344) a) b = fr m0 (1344 + (a + b)) := fun a b ↦ by rw [at', ← Nat.add_assoc]; exact (fr_add m0 (1344 + a) b).symm
      rw [k1] at a3
      rw [k2] at b3
      refine cont st' σ'' cp' pp' hk ha (frWords_nine (word hu1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ⟨hes, hps, k2.le, ?_, ⟨a4, a5⟩, ⟨b4, b5⟩⟩
      · have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt a2
        rwa [at'] at this
      · have := word a3
        rwa [at'] at this
      · have := word hu2
        rwa [at'] at this
      · have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt b2
        rwa [at2'] at this
      · have := word b3
        rwa [at2'] at this
      · have := cw 0 (by omega)
        rwa [show off (fr m0 1344) 48 + BitVec.ofNat 64 (8 * 0) = fr m0 (1344 + 48) from at2' 48 0] at this
      · have := cw 1 (by omega)
        rwa [show off (fr m0 1344) 48 + BitVec.ofNat 64 (8 * 1) = fr m0 (1344 + 56) from at2' 48 8] at this
      · have := cw 2 (by omega)
        rwa [show off (fr m0 1344) 48 + BitVec.ofNat 64 (8 * 2) = fr m0 (1344 + 64) from at2' 48 16] at this
      · by_cases hk0 : f.prods.length = 0
        · rw [hk0]; decide
        · have hm : (pp', 40 * f.prods.length) ∈ formBlocks cp' f.coeffs.size pp' f.prods.length ++ own := List.mem_append_left _ (List.mem_cons_of_mem _ (by unfold prodBlock; rw [ite_eq_right hk0]; exact List.mem_singleton.mpr rfl))
          exact Nat.lt_trans (own_live hk hm).2.2.2.1 (show (2 : Nat) ^ 61 < 2 ^ 63 by decide)

/-- **`powers(x, 3)`**: `x` at 928 of the frame, the `Vec` at 296. -/
theorem powers_step (hpw : PowersSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! powersLabel) (hs : Reaches s0 st)
    (stop : ∀ st', Reaches st st' → Runtime.AllocAbort st' → R st') (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 (ProverAsm.Statement.tableRegions powersTables)) (hT : ProverAsm.Statement.TablesAt m0 S powersTables)
    (hG : ∀ r ∈ ProverAsm.Statement.tableRegions powersTables, 0 < r.2 ∧ GotApart r.1 r.2) {x : E} (r1 : reg st.data .rdi = fr m0 296) (r2 : reg st.data .rsi = fr m0 928) (r3 : reg st.data .rdx = BitVec.ofNat 64 3)
    (hx : EsAt st.data.dmem (fr m0 928) [x])
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (p : BitVec 64), KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' ((p, 72) :: own) st'.data → After m0 rw s0 st powersLabel [(296, 320)] own st' →
      WordAt st'.data.dmem (fr m0 296) 8 3 → WordAt st'.data.dmem (fr m0 304) 8 p.toNat → WordAt st'.data.dmem (fr m0 312) 8 3 → EsAt st'.data.dmem p (LeanVM.Protocol.Verifier.powers x 3) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have ro : RegionsRo σ' st.data Sr [(fr m0 296, 24)] ((fr m0 928, 24) :: ProverAsm.Statement.tableRegions powersTables) := regions_ro H hSr h Ro hG (by omega) (by omega) (L := [(fr m0 928, 24)]) fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact reads_frame H (by omega) (by omega) (by omega) (by omega) (.inr (by omega))
  obtain ⟨wr, hrng⟩ := frame_range H (o := 296) (n := 24) (by omega) (by omega)
  have frx : ∀ q, InRange (fr m0 296) 24 q → scratchRet m0 S q := fun q hq ↦ by obtain ⟨o, ho, rfl, -⟩ := hrng q hq; exact H.xslot_stk (by omega)
  refine callee_step H (Q := PowersPost rt Sr σ' x 3 st.data) (E := Runtime.AllocAbort) hSr h hpc (fun hp hc ↦ ?_) hs (fun st' hr' he ↦ .done _ (stop st' hr' he)) fun m' hq ↦ ?_
  · have := hpw σ' x 3 st.data ⟨hp, hc.2, hc.1, fun i hi ↦ ?_, by rw [r3]; rfl, by omega, by rw [r2]; exact hx, Ro.tablesAt H h (by omega) (by omega) hT, by rw [r1, r2]; exact ro⟩
    · rw [← hpc] at this
      exact this.mono fun _ h ↦ h.imp_right fun h ↦ Runtime.AllocAbort.of_stop h.2
    · rw [r1]
      exact h.stk_map H (frx _ (inRange_lt' hi))
  · obtain ⟨σ'', p, hp, hgift, hh, hdf, ⟨hv, hes⟩, hu, hlv, hf⟩ := hq
    rw [r1] at hp hv hu
    have hlv : σ''.live = (p, 72) :: σ'.live := hlv
    have hf := hf.resolve_left (by omega)
    refine ⟨σ'', _, _, fun _ ↦ False, [], [(p, 72)], (p, 72) :: own, own, [(296, 320)], hp, hh, hdf, fun b ↦ ?_, fun _ hb ↦ absurd hb List.not_mem_nil,
      fun b hb ↦ ⟨hb, List.not_mem_nil⟩, fun q hq ↦ .inr (.inl ?_), fun q hq hx ↦ ?_, fun _ hx ↦ hx.elim, fun b hb q hq ↦ ?_, fun b hb ↦ (List.mem_cons.mp hb).symm.imp (fun hb ↦ ⟨hb, List.not_mem_nil⟩) fun e ↦ List.mem_singleton.mpr e,
      cons_nodup hp.2.2.1 hlv (fun c hc ↦ h.own.live c hc) (own_nodup h), fun st' e hk ha _ ↦ ?_⟩
    · rw [hlv]
      simp only [List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, or_false]
      exact or_comm
    · obtain ⟨o, ho, e, h1, h2⟩ := hrng q hq
      exact ⟨o, ho, e, _, List.mem_singleton.mpr rfl, h1, h2⟩
    · have hst := frx q hq
      exact ((hgift q hx).elim (fun hx ↦ h.stk_rt H hst (.inl hx)) fun hx ↦ ProverAsm.Runtime.not_none_of_some (h.stk_map H hst) hx).elim
    · obtain rfl := List.mem_singleton.mp hb
      have := (hf.1.2.2 _ hq).1
      rw [eq_add_off] at this
      exact this.imp_right fun hx ↦ .inl (hx.resolve_right id)
    · subst e
      obtain ⟨c1, a1, a2, a3, -⟩ := hv
      have hl : (LeanVM.Protocol.Verifier.powers x 3).length = 3 := rfl
      rw [hl] at a3
      have at' : ∀ o, off (fr m0 296) o = fr m0 (296 + o) := fun o ↦ (fr_add m0 296 o).symm
      rw [at'] at a2 a3
      exact cont st' σ'' p hk ha (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hu) (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt a2) (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt a3) hes

open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile in
/-- **`duplex(out, fs)`**: the transcript's state at 960 of the frame, the challenge at 928. -/
theorem duplex_step (hdu : DuplexSpec) (hSr : duplexStack + 2888 + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! duplexSym) (hs : Reaches s0 st)
    (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]) (hT : RcAt m0.dmem) {sp : Sponge} (r1 : reg st.data .rdi = fr m0 928) (r2 : reg st.data .rsi = fr m0 960) (hF : FsAt st.data.dmem (fr m0 960) sp)
    (cont : ∀ st' : MachineState, KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data → After m0 rw s0 st duplexSym [(928, 952), (960, 1200)] own st' →
      BytesAt st'.data.dmem (fr m0 928) (challengeOf (duplexed sp).state).toBytes → FsAt st'.data.dmem (fr m0 960) (duplexed sp) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.wide
  obtain ⟨w1, g1⟩ := frame_range H (o := 928) (n := 24) (by omega) (by omega)
  obtain ⟨w2, g2⟩ := frame_range H (o := 960) (n := 240) (by omega) (by omega)
  have n1 := H.xgf_nat (o := 928) (by omega)
  have n2 := H.xgf_nat (o := 960) (by omega)
  have hin : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] := List.mem_singleton.mpr rfl
  have rc := fun q hq ↦ Ro.now H h (q := q) ⟨_, hin, hq⟩
  have e : (rspOf st.data).toNat = (rspOf m0).toNat - 2944 := by rw [h.rsp, H.sub (by omega)]
  have es : (rspOf st.data - BitVec.ofNat 64 duplexStack).toNat = (rspOf m0).toNat - 2944 - duplexStack := by rw [Fragment.sub_toNat (by omega), e]
  have ws : NoWrap (rspOf st.data - BitVec.ofNat 64 duplexStack) (duplexStack + 8) := by show _ + _ ≤ 2 ^ 64; rw [es]; omega
  have wc : NoWrap ProverAsm.Statement.TranscriptTier.rcAddr ProverAsm.Statement.TranscriptTier.rcSize := (Ro.off _ hin).1
  have sst : ∀ q, InRange (rspOf st.data - BitVec.ofNat 64 duplexStack) (duplexStack + 8) q → scratchRet m0 S q := fun q hq ↦ stk_ret H (h.callee_ret H (by omega) (by omega) hq)
  refine pure_step H (L := [(928, 952), (960, 1200)]) (V := fun _ ↦ False) (kp := own) (hdu sp) hSr h hpc (fun hp hc ↦ ?_) hs (X := fun q ↦ InRange (fr m0 960) 240 q ∨ InRange (fr m0 928) 24 q) (fun _ hb ↦ hb) (fun m' hq ↦ ?_) (fun q hq ↦ .inl ?_)
    fun st' hq hk ha _ ↦ ?_
  · show st.data.df = false ∧ StackOk st.data duplexStack ∧ RcAt st.data.dmem ∧ FsAt st.data.dmem (reg st.data .rsi) sp ∧ Mapped st.data.dmem (reg st.data .rdi) 24 ∧
      Disjoint [stackRegion st.data duplexStack, (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize), (reg st.data .rsi, 240), (reg st.data .rdi, 24)]
    rw [r1, r2]
    refine ⟨hc.2, hp.1, fun i hi ↦ ?_, hF, fun i hi ↦ h.stk_map H ?_, fun r hr ↦ ?_, ?_⟩
    · have hl : Keccak.rcBytes.length = 192 := by decide
      exact (rc _ (inRange_lt' (show i < 192 by omega))).1.trans (hT i hi)
    · obtain ⟨o, ho, e, -⟩ := g1 _ (inRange_lt' hi)
      exact e ▸ H.xslot_stk (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [ws, wc, w2, w1]
    · have a1 : Apart ProverAsm.Statement.TranscriptTier.rcAddr ProverAsm.Statement.TranscriptTier.rcSize (fr m0 960) 240 := Fragment.apart_of_disjoint (by decide) (by decide) wc w2 fun q hq hq' ↦ by
        obtain ⟨o, ho, e, -⟩ := g2 _ hq'
        exact (rc q hq).2.2.2.2.2 (e ▸ H.xslot_stk (by omega))
      have a2 : Apart ProverAsm.Statement.TranscriptTier.rcAddr ProverAsm.Statement.TranscriptTier.rcSize (fr m0 928) 24 := Fragment.apart_of_disjoint (by decide) (by decide) wc w1 fun q hq hq' ↦ by
        obtain ⟨o, ho, e, -⟩ := g1 _ hq'
        exact (rc q hq).2.2.2.2.2 (e ▸ H.xslot_stk (by omega))
      have a3 : Apart (stackRegion st.data duplexStack).1 (stackRegion st.data duplexStack).2 ProverAsm.Statement.TranscriptTier.rcAddr ProverAsm.Statement.TranscriptTier.rcSize := Fragment.apart_of_disjoint (by show 0 < 296 + 8; omega) (by decide) ws wc fun q hq hq' ↦ (rc q hq').2.2.2.2.2 (sst q hq)
      have es' : (stackRegion st.data duplexStack).1.toNat = (rspOf m0).toNat - 2944 - 296 := es
      refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact a3
        · unfold Apart; rw [es', n2]; show _ + (296 + 8) ≤ _ ∨ _; omega
        · unfold Apart; rw [es', n1]; show _ + (296 + 8) ≤ _ ∨ _; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [a1, a2]
      · obtain rfl := List.mem_singleton.mp hr
        unfold Apart
        rw [n1, n2]
        omega
  · obtain ⟨-, -, hso, hsv, hdf⟩ := hq
    rw [r1, r2] at hso
    exact ⟨hsv, fun q hq ↦ hso q fun hx ↦ hq (hx.elim (fun hx ↦ .inr (.inl hx)) fun hx ↦ hx.elim (fun hx ↦ .inr (.inr hx)) .inl), hdf⟩
  · rcases hq with hq | hq
    · obtain ⟨o, ho, e, h3, h4⟩ := g2 q hq
      exact ⟨o, ho, e, (960, 1200), by simp, h3, h4⟩
    · obtain ⟨o, ho, e, h3, h4⟩ := g1 q hq
      exact ⟨o, ho, e, (928, 952), by simp, h3, h4⟩
  · obtain ⟨hb, hf, -⟩ := hq
    rw [r1] at hb
    rw [r2] at hf
    exact cont st' hk ha hb hf

end

#guard_axioms scaled_step
#guard_axioms powers_step
#guard_axioms duplex_step

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
