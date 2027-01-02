module

public import ProverAsm.Bus.X64.Balance.Decompose.KGrow
public import ProverAsm.Bus.X64.Balance.Decompose.BkEnd
public import ProverAsm.Bus.X64.Balance.Decompose.WalkBlocks
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Edge

/-!
# `prove_balance`'s blocks loop: the side's end, the jobs' buffer freed

At the blocks' end with no jobs (ghost 83 zero) but a buffer (ghost 84 nonzero: the jobs' block), `cH s`'s walk calls
`free` on the buffer (`cbF s`) and returns at the side's end (`cEnd s`). The runtime takes the block back; the side's
other blocks, the data `DecStatic` reads, the transcript and the blocks `L` keep their bytes (`PSide.swap` with no new
block). `cEnd_free`: `PH s b` at the blocks' last to `PDec (s + 1)` at `cEnd s`.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

/-- **`free` of the jobs' buffer** (5313): from `cH s` at the blocks' last (`b + 1` their count) with no jobs and a
buffer, after the call at the side's end, `PH s b` to `PDec (s + 1)`. -/
theorem cEnd_free (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hfree : FreeSpec rt Sr)
    {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a o s b) g st (rtRel (widen a σ0).own))
    {lf : Leaf} (hok : leafOk (cH s) (.callTo (cbF s)) lf = true) {st1 : MachineState}
    (hl : lf.Holds ((cH s).envAt k g st.data) k st1) (hstop : lf.stop = .call "free" 5314)
    (hwO : writesWithin lf.S limO = true)
    (hlen : b + 1 = (sideBlks a s).length) (h83 : g 83 = 0) (h84 : g 84 ≠ 0) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cEnd s)
      (PDec rt S σ0 m0 a o (s + 1)) g' st2 (rtRel (widen a σ0).own)) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨-, -, -, hrsp⟩ := leafOk_call_low hok
  have hσ := leafOk_call_sigma (c := cbF s) rfl hok
  have hm := hl.1
  have h0 : (cH s).rs[0]? = some (17, fsz + 72) := rfl
  have hb0 := Balance.region0 hA h0 (d := st.data)
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  -- the side's facts after the leaf, which writes only the frame below the pushes
  have hP1 : PH rt S σ0 m0 a o s b g st1.data :=
    psideO_leaf h hS (by omega) hA hb0 hA.p hm hwO (fun _ _ => rfl) rfl fun _ _ _ _ _ hB hLk hq =>
      blkFacts_keep hs (fun _ _ => rfl) hB.nw hLk hq
  obtain ⟨hdf1, hin1, hag1, σ, hPI⟩ := id hP1
  obtain ⟨hrt1, hk01, -, -, -, -, -, -, -, -, -, -, -, -, L1, -, -, -, hB1, -⟩ := id hPI
  have hWnw : ∀ x ∈ jobsW g, NoWrap x.1 x.2 := fun x hx => hB1.nw x (List.mem_append_left _ (List.mem_append_left _ hx))
  have hjw : jobsW g = [(g 82, 16 * (g 84).toNat)] := by simp only [jobsW, h84, ↓reduceIte]
  have hrdi : reg st1.data .rdi = g 82 :=
    (hm.regs .rdi (.var 82) (leafOk_call_arg hok (c := cbF s) (by simp [cbF]))).trans rfl
  have hpre : FreePre rt Sr σ (16 * (g 84).toNat) st1.data ∧ ProverAsm.Runtime.CallRule st1.data := by
    refine ⟨⟨callee_rtPreW h hSr hrsp1 hk01.mem hrt1, .inr ?_⟩, ProverAsm.Runtime.CallRule.of_sub h.toBalanceEntry.align hrsp1 (by decide) hdf1⟩
    rw [hrdi]
    obtain ⟨-, hnb, hlv⟩ := hB1.2 _
      (List.mem_append_left _ (List.mem_append_left _ (by rw [hjw]; exact List.mem_singleton_self _)))
    exact ⟨hlv, hnb.1, hnb.2.1, fun i hi hs => stack_srcW h (callee_stack h.toBalanceEntry hSr hrsp1 hs).1 (hnb.2.2 i hi).1⟩
  have he : callEntry ((cH s).envAt k g st.data) lf.stop = some (Kraken.Labels.label! "free") := by
    rw [hstop]; rfl
  refine (Balance.At2.callStep (Stp := fun _ => False) hA hok hl he
    (Qc := fun m m' => FreePost rt Sr σ (16 * (g 84).toNat) m m' ∧ m'.df = false)
    (fun m hm => (hfree σ _ m hm).mono fun _ h => .inl h) hpre
    (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ InBlk (jobsW g) q ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := PDec rt S σ0 m0 a o (s + 1)) (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => h.elim (fun h => ⟨_, h⟩) False.elim
  obtain ⟨⟨σ', hpost, hh⟩, hdf2⟩ := hq2
  -- the gift within the jobs' block; the live blocks but the jobs' kept
  obtain ⟨G, hpost, hGj, hkl, hln⟩ : ∃ G : BitVec 64 → Prop, RtPostGive rt Sr σ σ' G (InBlk (jobsW g)) st1.data st2.data ∧
      (∀ q, G q → InBlk (jobsW g) q) ∧ (∀ x ∈ σ.live, x ∉ jobsW g → x ∈ σ'.live) ∧ ∀ x ∈ σ'.live, x ∈ σ.live := by
    rcases hpost with ⟨-, hp, hlv⟩ | ⟨-, hp, hlv⟩
    · exact ⟨_, give_mono hp fun _ h => h.elim, fun _ h => h.elim, fun x hx _ => by rw [hlv]; exact hx, fun x hx => by rwa [hlv] at hx⟩
    · rw [hrdi] at hp hlv
      have hG : ∀ q, InRange (g 82) (16 * (g 84).toNat) q → InBlk (jobsW g) q := fun q hq =>
        inBlk_of_inRegions hWnw ⟨_, by rw [hjw]; exact List.mem_singleton_self _, hq⟩
      refine ⟨_, give_mono hp hG, hG, fun x hx hxW => ?_, fun x hx => by rw [hlv] at hx; exact List.mem_of_mem_erase hx⟩
      rw [hlv]
      exact (List.mem_erase_of_ne fun he => hxW (by rw [he, hjw]; exact List.mem_singleton_self _)).mpr hx
  have hcall := rt_call_eff_mixW (B := cEnd s) (g' := (cbF s).ghosts (cH s) lf.S ((cH s).envAt k g st.data) st2.data)
    (p := 7) h hSr hA h0 hrsp1 hk1 hrt1 hpost (Gx := InBlk (jobsW g)) (clim := []) (fun q hq => .inr (hGj q hq))
    (fun q hq => (blk_byte hB1 hq.left.left).1) (fun _ h => h)
    (fun r b' n hr t ht hc => by
      have := cut_bytes (B := cH s) h hS rfl rfl rfl hA (bCut_nib hA) hr t ht
      exact not_src this.1 this.2.1 (blk_byte hB1 hc.left.left).1)
    (fun r b' n hr t ht => by
      have := cut_bytes (B := cH s) h hS rfl rfl rfl hA (bCut_nib hA) hr t ht
      exact ⟨entry_not_own hrt1 this.1 this.2.1, this.2.2⟩)
  -- the ghosts after the call: as they were
  have hg' : (cbF s).ghosts (cH s) lf.S ((cH s).envAt k g st.data) st2.data = g := funext fun j => by
    show gC (sigmaOf (cH s) (cbF s).B lf.S (exOf (cbF s).res (cbF s).resM)) (cbF s).res (cbF s).resM _ _ j = _
    rw [hσ]
    rfl
  rw [hg'] at hcall ⊢
  have hB : (cbF s).B = cEnd s := rfl
  refine ⟨hcall, fun q hq => by simp [cbF] at hq, ?_⟩
  rw [hB]
  refine ⟨fresh2_none (show (cEnd s).rs.length ≤ 7 by rw [cEnd_rs]; decide), ?_, ?_, ?_⟩
  · intro q hq
    rw [cEnd_aliases] at hq
    cases hq
  · intro q hq
    rw [cEnd_bounds] at hq
    exact alignD_ok h hS (region0 (cEnd_rs0 s) (base17 hA)) q hq
  -- the side's facts: no block written
  refine pdec_succ_done (W := noW) hs hlen h83 rfl (PSide.swap h hSr (by omega) hPI hin1 hag1 hdf2 hrsp1 hpost hh
    (fun q hq => .inr (hGj q hq)) (fun q hq _ => hGj q hq) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
    List.Pairwise.nil hkl (fun x hx => .inl (hln x hx)) (fun _ hx => nomatch hx) (fun _ _ => rfl)
    fun r cs L hB hLk hq => ?_)
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, hF, hJ, q10⟩ := hq
  have hnil : (blocksRun a r s cs (b + 1)).2 = [] := List.eq_nil_of_length_eq_zero (by rw [← hJ.1, h83]; rfl)
  refine ⟨q1, q2, q3, q4, q5, q6, q7, hF.keep (fun x hx => hB.nw x (List.mem_append_right _ hx)) hLk, ?_, q10⟩
  rw [hnil] at hJ ⊢
  exact ⟨hJ.1, hJ.2.1, ⟨hJ.2.2.1.1, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, hJ.2.2.2⟩

end

end

end ProverAsm.Bus.X64.Balance.Decompose
