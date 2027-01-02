module

public import ProverAsm.Whir.Rec.Grind.Piece
public import ProverAsm.Whir.Rec.Grind.Cuts
public import ProverAsm.Whir.Rec.Kit.Walk2
public import ProverAsm.Whir.Rec.Kit.Duplex
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Heavy

/-!
# The draw of `λ` in a level that is not the last (3221 to 3238)

`edge_lambda`: after the queries no ground challenge waits, so the code clears the tag, which is clear, and calls `duplex`: `λ` is the next challenge of the sponge.
-/

namespace ProverAsm.Whir.Rec.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.Whir (VecUsizesAt)
open ProverAsm.Statement.TranscriptTier (DuplexSpec duplexStack duplexSym duplexed)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Statement.Transcript (sampled)
open ProverAsm.Model.Whir.Recursive (LevelState)

public section

theorem twoD : TwoRegions cD := ⟨rfl, rfl, rfl, by decide⟩

theorem duplex_mem : duplexSym ∈ recCallees := callee_of_site 3237 (by decide +kernel) (by decide +kernel)

theorem keepsD {S : SState} {rs : List Reg64} (h : keepsRegs S rs = true) {r : Reg64} (hr : r ∈ rs) : S.reg r = some (.reg r) := by simpa using List.all_eq_true.mp h r hr

/-- The tag of a sponge's ground challenge, where none waits. -/
theorem tag_zero {d : DataMem} {p : BitVec 64} {sp : Sponge} (h : ProverAsm.Statement.Transcript.X64.StateAt d p sp) (hg : sp.ground = none) : WordAt d p 8 0 := by
  obtain ⟨bytes, ⟨-, spare, -, rfl⟩, hb⟩ := h
  refine ProverAsm.Bus.X64.wordAt_of_usizeAt (n := 0) ⟨by decide, fun i hi ↦ ?_⟩
  rw [hg, ProverAsm.Statement.Transcript.groundBytes] at hb
  have hi' : i < (wordBytes (0 : Nat).toUInt64).length := hi
  have := hb i (by simp only [List.length_append]; exact Nat.lt_of_lt_of_le hi' (by simp only [Nat.add_assoc]; exact Nat.le_add_right _ _))
  rw [this]
  simp only [List.append_assoc]
  exact congrArg some (List.getElem_append_left hi')

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData}
  {own : List (BitVec 64 × Nat)} {k i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {sp : Sponge} {pf : List UInt8} {ptr : BitVec 64} {qs : List Nat} {s0 st : MachineState}
  {R : MachineState → Prop}

/-- **From the sampler's return to `duplex`'s**: `λ` is in the frame at 2656, the value's first word at 2568. -/
theorem edge_lambda (hp : Placed recCode k) (hDu : DuplexSpec) (hn : duplexStack + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0)
    (htb : sc.tbs 0 = tb) (h1 : 1 ≤ level.logInvRate) (h2 : 1 ≤ next.logInvRate) (h : Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ' own [ptr] sp pf st.data)
    (hg0 : sp.ground = none) (hvq : VecUsizesAt st.data.dmem (fr m0 1856) ptr qs) (hhq : Held own ptr (8 * qs.length)) (hpc : st.pc = Host.addrOf (k + 3221)) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 3238) → reg st'.data .r14 = fr m0 2656 → WordAt st'.data.dmem (fr m0 2568) 8 (reg st.data .r14).toNat → EAt st'.data.dmem (fr m0 2656) (sampled sp).1 →
      Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ' own [ptr] (sampled sp).2 pf st'.data → VecUsizesAt st'.data.dmem (fr m0 1856) ptr qs → Reaches s0 st' →
      Eventually (step1 Host.exe) R st')
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨lines, hk0⟩ := h.base.kept
  obtain ⟨pb, hps, hbl, hnd, hA⟩ := h.base.transcript
  have hnb : (pb.blocks.map (·.1)).Nodup := (List.nodup_append.mp hnd).2.1
  have htag := tag_zero hps.1 hg0
  have hpw := (H.regs _ List.mem_cons_self).1.1
  have hpin : ∀ q, InRange a.ps 8 q → InRange a.ps ProverAsm.Statement.Whir.proverStateBytes q := fun q hq ↦ by
    unfold InRange ProverAsm.Statement.Whir.proverStateBytes at *
    omega
  have hoff : ∀ q, InRange a.ps 8 q → ¬ scratchRet m0 S q ∧ ¬ InRange (off (rspOf m0) 8) 8 q := fun q hq ↦
    ⟨fun hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, hpin q hq⟩, fun hx ↦ by
      obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hx
      have hs := (slot_cases H hAr (F := recFrame) (by omega) (o := recFrame + 8 + j) (by omega)).1
      refine hs.2.2 ⟨_, List.mem_cons_self, ?_⟩
      have : slot m0 recFrame (recFrame + 8 + j) = q := by
        rw [e]
        unfold slot
        show _ = rspOf m0 + 8#64 + BitVec.ofNat 64 j
        rw [BitVec.ofNat_add, BitVec.ofNat_add]
        generalize BitVec.ofNat 64 recFrame = x
        generalize BitVec.ofNat 64 j = y
        rw [show BitVec.ofNat 64 8 = 8#64 from rfl]
        bv_omega
      rw [this]
      exact hpin q hq⟩
  let g := ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [a.ps, 0]
  have hwf : (cD.envAt k g st.data).WFRo := frame2_wf H hAr hk0 hS rfl rfl (by decide) htag.1
    (by have : a.ps.toNat + 288 ≤ 2 ^ 64 := hpw; show a.ps.toNat + 8 ≤ 2 ^ 64; omega) hoff
  have b0 : (cD.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  have b1 : (cD.envAt k g st.data).base 1 = a.ps := rfl
  have hp1 : (Sym.ptr 1 0).eval (cD.envAt k g st.data) = a.ps := by
    show (cD.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = a.ps
    rw [b1]
    simp
  refine walk2 twoD hp wD hpc hwf (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial, trivial⟩ hr (And.intro ?_ ⟨fun st1 hl1 _ ↦ ?_, trivial⟩)
  · obtain rfl := List.mem_singleton.mp hp'
    refine hk0.rsp.trans ((ptr_at (env := cD.envAt k g st.data) rfl 0).trans ?_).symm
    simp [slot]
  · simp only [cD, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · have := h.base.fixed.words (7824, a.ps.toNat) (by simp [recFixed])
      rw [hk0.rsp] at this
      rw [b0, hp1]
      exact (slot_at m0 recFrame 7824).symm ▸ this
    · rw [b1, show a.ps + BitVec.ofNat 64 0 = a.ps from BitVec.add_zero _]
      exact htag
  rotate_left
  · -- a ground challenge would wait
    exfalso
    have hc : (!(low .W64 (0 : BitVec 64) == low .W64 1#64)) = false := hl1.2.1.1
    exact absurd hc (by decide)
  intro st1 hl1 hr1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := wD_ok
  obtain ⟨hk1, hf1, hx1⟩ := leaf2 (f' := recFrame + 8) (o := 0) H hAr hk0 (by omega) hS hwf rfl hl1 o2 (by omega) o1 (fun p hp' ↦ by
    simp only [limD, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl ⟨rfl, by show 8 + 40 ≤ recFrame; omega⟩
    · exact .inl ⟨rfl, by show 2584 + 40 ≤ recFrame; omega⟩
    · exact .inr ⟨rfl, Nat.le_refl _, fun q hq ↦ .inl (hpin q hq)⟩)
  have htag1 : WordAt st1.data.dmem a.ps 8 0 := by
    have hw := leaf_word (b := a.ps) (n := 8) hl1.1 o8 rfl
    rw [show a.ps + BitVec.ofNat 64 0 = a.ps from BitVec.add_zero _] at hw
    exact hw
  have hx : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    by_cases hb : InRange a.ps 8 q
    · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hb
      rw [htag1.byte hj, htag.byte hj]
    · exact hx1 q hq fun _ _ _ ↦ hb
  obtain ⟨hs1, hps1⟩ := off_step H hk0 hx hbl hps
  have hdi : reg st1.data .rdi = slot m0 recFrame 2656 := (hl1.1.regs .rdi _ o3).trans (ptr_at (env := cD.envAt k g st.data) rfl 2656)
  have hsi : reg st1.data .rsi = a.ps := (hl1.1.regs .rsi _ o4).trans hp1
  have h2568 : WordAt st1.data.dmem (fr m0 2568) 8 (reg st.data .r14).toNat := by
    have hw := leaf_word (b := rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (n := 7840) hl1.1 o7 rfl
    rw [slot_at] at hw
    exact hw
  refine call_step (abort_stop fun m hm ↦ (hDu sp m hm).mono fun _ h ↦ .inl h) hl1.2.2.1 (duplex_pre hE hI htb hk1 (by omega) (by decide) hn (by omega) hps1 hbl hnb hdi hsi) hr1
    (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_) fun st' h1 h2 ↦ stop _ (rec_sub duplex_mem hr1 hl1.2.2.1 h1 h2)
  rw [hl1.2.2.2] at hpc2
  obtain ⟨hk2, hf2, hs2, hsv, hlam, hps2⟩ := duplex_back (f' := recFrame) H hAr hk1 (by omega) hn (by omega) hps1 hbl hdi hsi hq2 (rsp_back hk1.rsp hsp2)
  have hreg : ∀ r ∈ [Reg64.r13, .r12, .rbx, .r15], reg st2.data r = reg st.data r := fun r hr ↦ by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> rfl
    exact (hsv r hc).trans (hl1.1.regs r _ (keepsD o6 hr))
  have hs := hs1.trans hs2
  have hf := hf1.trans hf2
  rw [show duplexed sp = (sampled sp).2 from (congrArg (·.2) (ProverAsm.Transcript.X64Tier.sampled_none hg0)).symm] at hps2
  have hlam : EAt st2.data.dmem (fr m0 2656) (sampled sp).1 := by
    rw [ProverAsm.Transcript.X64Tier.sampled_none hg0]
    exact hlam
  exact cont st2 hpc2 ((hsv .r14 rfl).trans ((hl1.1.regs .r14 _ o5).trans (ptr_at (env := cD.envAt k g st.data) rfl 2656))) (hf2.word (by decide) (by decide) h2568) hlam
    (h.step hE h1 h2 ⟨lines, hk2⟩ hf (by decide) hs (fun _ h ↦ h) (fun _ h _ ↦ h) ⟨pb, hps2, hbl, hnd, hA⟩ hreg)
    ⟨(hf.fr (o := 1856) (n := 24) (by decide) (by decide)).vec hvq.1, (Eqs.ofOwn hs hhq).usizes hvq.2⟩ hr2

end

end ProverAsm.Whir.Rec.Grind
