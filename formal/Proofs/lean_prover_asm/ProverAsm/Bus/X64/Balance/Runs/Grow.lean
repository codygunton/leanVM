module

public import ProverAsm.Bus.X64.Balance.Site
public import ProverAsm.Bus.X64.Balance.Runs.Kit
import ProverAsm.Heavy

/-!
# A `Vec` of the frame grows, in `leaf::prove_balance`

`Body.grown`: a cut's `Body` after a call that grows the `Vec` whose capacity and address are at `o` in the frame (`GrownPost`: `do_reserve_and_handle`, each `grow_one`). The blocks `R` held beside the `Vec`'s stay.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap)
open ProverAsm.Statement.RawVec (GrownPost RawVecAt)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open

public section

variable [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {R : List (BitVec 64 × Nat)} {m m' : MachineData} {h : VecHdr} {P : Nat → Prop} {size align keep Sr o : Nat}

theorem Body.grown (hE : AtEntry c) (hb : Body c σ' lines (h.block size ++ R) 8 m) (hS : Sr + 2464 ≤ c.S) (ho : o + 16 ≤ 2408) (hdi : reg m .rdi = bf c.m0 o) (hp : GrownPost size align c.rt Sr σ' h P keep m m')
    (hsp : rspOf m' = rspOf m + 8#64) :
    ∃ σ'' h', Body c σ'' lines (h'.block size ++ R) 0 m' ∧ Stay c [(o, o + 16)] ((balancePs c.m0, 288) :: R) m m' ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ RawVecAt m'.dmem (bf c.m0 o) h' ∧ P h'.cap.toNat ∧
      size * h'.cap.toNat < 2 ^ 63 ∧ h'.ptr.toNat % align = 0 ∧ BytesAt m'.dmem h'.ptr (bytesOf m.dmem h.ptr (size * keep)) := by
  have H := hE.home
  have hA := hE.args
  have hk := hb.call
  have hSr : Sr + (2456 + 8) ≤ c.S := hS
  obtain ⟨σ'', h', hr, hv, hP, hsz, hal, -, hby, hl, hmv, hno, -, hh, hdf⟩ := hp
  rw [hdi] at hr hv hno
  have hnd := ProverAsm.Whir.Open.own_nodup hk
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hnd
  have hin : ∀ b ∈ h.block size, b ∈ h.block size ++ R := fun b hb ↦ List.mem_append_left _ hb
  have hfr : ∀ q, InRange (bf c.m0 o) 16 q → scratch c.m0 c.S q ∧ ¬ InRange (rspOf c.m0 - 48#64) 48 q := fun q hq ↦ mine_frame hE (by omega) (by omega) hq
  have hG : ∀ q, (InRange (bf c.m0 o) 16 q ∨ InRegions (h.block size) q) → Mine c.S (balancePs c.m0) (h.block size ++ R) c.m0 q := fun q hq ↦ by
    rcases hq with hq | ⟨b, hb, hq⟩
    · exact .inl (hfr q hq)
    · exact .inr (.inr ⟨b, hin b hb, hq⟩)
  have hnew : ∀ b ∈ h'.block size, b ∈ h.block size ∨ ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (h.block size) q := fun b hb ↦ hmv.elim (fun he ↦ .inl (he ▸ hb)) fun hx ↦ .inr fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_off hq
    exact ((hx b hb).2.2 i hi).1
  have fresh : ∀ b ∈ h'.block size, b ∉ R := fun b hb hb' ↦ by
    have ho := List.mem_append_right (h.block size) hb'
    rcases hnew b hb with hx | hx
    · exact n3 b hx b hb' rfl
    · have hlv := own_live hk ho
      have hq : InRange b.1 b.2 b.1 := by unfold InRange; rw [BitVec.sub_self]; exact hlv.2.2.2.2.1
      rcases hx b.1 hq with hx | hx | ⟨b', hb'', hq'⟩
      · exact hk.own_rt ho hq (.inl hx)
      · exact hk.own_rt ho hq (.inr (.inl hx))
      · have e := own_eq hk ho (hin b' hb'') hq hq'
        exact n3 b' hb'' b' (e ▸ hb') rfl
  have one : ∀ k : VecHdr, (k.block size).Nodup := fun k ↦ by
    unfold VecHdr.block
    split
    · exact List.nodup_nil
    · exact List.nodup_singleton _
  -- The live blocks.
  classical
  let extra := (h.block size).filter fun b ↦ b ∈ σ''.live
  have hlive : LiveSwap σ' σ'' (h.block size) (h'.block size ++ extra) := fun b ↦ by
    have hmem : b ∈ σ''.live ↔ b ∈ h'.block size ∨ b ∈ (h.block size).foldl List.erase σ'.live := by rw [hl, List.mem_append]
    by_cases he : b ∈ h.block size
    · simp only [he, not_true_eq_false, and_false, false_or, List.mem_append, extra, List.mem_filter, true_and, decide_eq_true_eq]
      exact ⟨.inr, fun hx ↦ hx.elim (fun hx ↦ hmem.mpr (.inl hx)) id⟩
    · have hx : b ∈ (h.block size).foldl List.erase σ'.live ↔ b ∈ σ'.live := by
        revert he
        unfold VecHdr.block
        split
        · exact fun _ ↦ Iff.rfl
        · intro he
          simp only [List.foldl_cons, List.foldl_nil]
          exact List.mem_erase_of_ne fun e ↦ he (e ▸ List.mem_singleton_self _)
      rw [hmem, hx]
      simp only [List.mem_append, extra, List.mem_filter, he, not_false_eq_true, and_true, false_and, or_false]
      exact or_comm
  have hsp' : rspOf m' = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [hsp, hk.rsp]
    generalize rspOf c.m0 = x
    bv_omega
  refine ⟨σ'', h', hb.rtCall hE hSr hr hh hsp' hdf hlive (fun b hb ↦ .inl (hin b hb)) hG (fun q hq ho ↦ ?_) (fun q hq ↦ hq) (fun b hb ↦ ?_) (fun b hb ↦ ?_) (nodup_new (one h') n2 fresh), ⟨frSame_rt H hA hk hSr hr fun o' ho' hq ↦ ?_, ?_⟩, hr.1.1, hv, hP, hsz,
    hal, hby⟩
  · rcases hq with hq | hq
    · exact absurd ho (hno q ⟨_, List.mem_singleton_self _, hq⟩)
    · exact hq
  · rcases List.mem_append.mp hb with hb | hb
    · exact (hnew b hb).imp_left (hin b)
    · exact .inl (hin b (List.mem_filter.mp hb).1)
  · rcases List.mem_append.mp hb with hb | hb
    · exact .inr (List.mem_append_left _ hb)
    · exact .inl ⟨List.mem_append_right _ hb, fun hx ↦ n3 b hx b hb rfl⟩
  · have hst := (slot_cases H hA (F := 2456) (by omega) ho').1
    rcases hq with hq | ⟨b, hb, hq⟩
    · have hn := H.slot_nat hA.wrap (F := 2456) (by omega) ho'
      have := bf_range hE (by omega) (by omega) hq
      exact ⟨(o, o + 16), by simp, by omega⟩
    · exact ((hk.own_src (hin b hb) hq).elim hst.1 fun ⟨r, hr, hx⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hx⟩).elim
  · have hps : ∀ q, InRange (balancePs c.m0) 288 q → ¬ (InRange (bf c.m0 o) 16 q ∨ InRegions (h.block size) q) := fun q hq hx ↦ by
      rcases hx with hx | ⟨b, hb, hx⟩
      · exact H.stk_blocks (stk_ret H (hfr q hx).1) ⟨_, List.mem_cons_self, hq⟩
      · exact hk.own_ps H (hin b hb) hx hq
    refine ownSame_cons (ps_same_rt H hk (by omega) hSr hr hps) (ownSame_rt H hk (by omega) hSr hr (fun b hb ↦ List.mem_append_right _ hb) fun b hb q hq hq' ↦ ?_)
    have ho := List.mem_append_right (h.block size) hb
    rcases hq' with hq' | ⟨b', hb', hq'⟩
    · exact hk.own_stk H ho hq (stk_ret H (hfr q hq').1)
    · have e := own_eq hk ho (hin b' hb') hq hq'
      exact n3 b' hb' b' (e ▸ hb) rfl

#guard_axioms Body.grown

end

end ProverAsm.Bus.X64.Balance.CutState
