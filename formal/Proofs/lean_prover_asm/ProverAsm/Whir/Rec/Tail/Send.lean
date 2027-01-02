module

public import ProverAsm.Whir.Rec.Tail.State
import ProverAsm.Whir.Rec.Tail.Walks
import all ProverAsm.Whir.Rec.Tail.Walks
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.Kit.Scalar
import ProverAsm.Whir.Rec.Kit.Duplex
import ProverAsm.Whir.Rec.Grind.Model
import ProverAsm.Transcript.X64Tier.Draw
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# The last level's sumcheck: the message and the challenge (x86-64)

`tail_send`: from the start of a round (directive 7954) each run comes to directive 7991 with both scalars of the message sent and the challenge drawn, or stops at a refused allocation inside `add_scalar`.
-/

namespace ProverAsm.Whir.Rec.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Whir.Rec.Rounds
open ProverAsm.Model.Transcript (ProverState Holds holds_observe holds_sample)
open ProverAsm.Statement.TranscriptTier (addScalarStack duplexStack DuplexSpec)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

set_option linter.unusedSectionVars false

@[expose] public section

/-- What a round's message and challenge write in the frame. -/
def wroteS : List (Nat × Nat) := [(288, 312), (960, 968), (992, 1000), (3136, 3208)]

end

public section

theorem none_extra [Kraken.Labels] {S : Nat} {m0 m : MachineData} : Extra S m0 m [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mA : MachineData} {lines : Nat → BitVec 64 × Nat} {X P : List (BitVec 64 × Nat)} {k : Nat} {ps : ProverState} {pb : PsBufs} {sp : Sponge} {st s0 : MachineState} {R : MachineState → Prop} {x0 x2 : E}

private theorem oneC : OneRegion Tail.atC recFrame 8 := ⟨rfl, rfl, rfl, ⟨[3136], rfl, by decide⟩, rfl, rfl, by decide⟩

/-- **The challenge**, where no challenge of a `grind` waits (directive 7978). -/
theorem tail_draw (hp : Placed recCode k) (hdup : DuplexSpec) (hSd : duplexStack + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h : Way rt S σ T pool wp tb cell sc a m0 mA X recFrame P ps σ1 lines pb sp st.data) (hg : ps.fs.ground = none) (h13 : reg st.data .r13 = a.ps) (hpc : st.pc = Host.addrOf (k + 7978)) (hr : Reaches s0 st)
    (cont : ∀ st' sp', Way rt S σ T pool wp tb cell sc a m0 mA X recFrame P (ps.sample keccakF1600).2 σ1 lines pb sp' st'.data → FrSame m0 recFrame frN [(288, 312)] st.data.dmem st'.data.dmem → OwnSame (P ++ X) st.data.dmem st'.data.dmem →
      BytesAt st'.data.dmem (fr m0 288) (ps.sample keccakF1600).1.toBytes → st'.pc = Host.addrOf (k + 7991) → (∀ r ∈ [Reg64.rbx, .r12, .r14, .r15], reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hsg : sp.ground = none := h.holds.ground.symm.trans hg
  have hpw : NoWrap a.ps 288 := (H.regs _ List.mem_cons_self).1.1
  have hz := ProverAsm.Transcript.X64Tier.FsAt.tag_zero (show ProverAsm.Statement.TranscriptTier.FsAt st.data.dmem a.ps sp from h.state.1) hsg
  have hzw : WordAt st.data.dmem a.ps 8 0 := ⟨fun i hi ↦ by rw [hz i hi]; rfl, by
    unfold wordOf
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    show ((st.data.dmem.get? (a.ps + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i = 0
    rw [hz i (List.mem_range.mp hi), Option.getD_some]
    exact Nat.zero_mul _⟩
  have hEx : Extra S m0 st.data [(a.ps, 288)] := by
    refine ⟨fun r hr' ↦ ?_, fun r hr' q hq hs ↦ ?_, List.pairwise_singleton _ _⟩
    · obtain rfl := List.mem_singleton.mp hr'
      refine ⟨fun i hi ↦ ?_, hpw, Nat.succ_pos 287⟩
      obtain ⟨freed, hf, -, hK⟩ := h.kept.run
      have hq : InRange a.ps proverStateBytes (a.ps + BitVec.ofNat 64 i) := inRange_lt' hi
      exact hK _ (fun hx ↦ hx.elim (H.ps_rt hq).2 fun ⟨r, hr, hin⟩ ↦ H.ps_blocks hq ⟨r, hf r hr, hin⟩) (H.psMap i hi)
    · obtain rfl := List.mem_singleton.mp hr'
      exact H.stk_blocks hs ⟨_, List.mem_cons_self, hq⟩
  let g := gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [a.ps]
  have hA : WideAt m0 recFrame [(a.ps, 288)] atE g := rfl
  have b1 : ∀ {d : MachineData}, (atE.envAt k g d).base 1 = a.ps := fun {d} ↦ wide_base' (i := 0) (r := (a.ps, 288)) hA rfl
  have p1 : ∀ {d : MachineData}, (NativeRustcX64.Sym.ptr 1 0).eval (atE.envAt k g d) = a.ps := fun {d} ↦ by
    show (atE.envAt k g d).base 1 + BitVec.ofInt 64 0 = _
    rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine wide_walk H h.kept hS8 hp wE hA hEx hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun st5 hl5 hr5 ↦ ?_, trivial⟩
  · simp only [atE, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · refine h.kept.rsp.trans ((wide_ptr hA 0).trans ?_).symm
      simp [slot]
    · exact h13.trans p1.symm
  · obtain rfl := List.mem_singleton.mp hw
    refine ⟨rfl, ?_⟩
    show WordAt _ ((atE.envAt k g st.data).base 1 + BitVec.ofNat 64 0) 8 0
    rw [b1, show a.ps + BitVec.ofNat 64 0 = a.ps from BitVec.add_zero _]
    exact hzw
  have okE : writesWithin wE.S0 [(0, 0, 8), (1, 0, 8)] = true ∧ hasWord atE wE.S0 1 0 (.lit 0) = true := by decide +kernel
  obtain ⟨hk5, hf5, hx5⟩ := wide_leaf (f' := recFrame + 8) (o := 0) H hAr h.kept (by omega) hS8 hA hEx hl5 rfl (by omega) okE.1 (fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨0, (a.ps, 288), rfl, rfl, (show 8 ≤ 288 by decide), fun q hq ↦ .inl hq⟩)
  have hkeep : ∀ q, ¬ scratchRet m0 S q → ¬ (a.ps.toNat + 0 ≤ q.toNat ∧ q.toNat < a.ps.toNat + 8) → st5.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ hx5 q h1 fun p hp' i r e hi ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · cases e
    · obtain rfl : i = 0 := by simpa using e.symm
      cases hi
      exact h2
  have hz5 : WordAt st5.data.dmem (a.ps + BitVec.ofNat 64 0) 8 (0 : BitVec 64).toNat := wide_word (i := 0) (r := (a.ps, 288)) hA hl5 okE.2 rfl
  rw [show a.ps + BitVec.ofNat 64 0 = a.ps from BitVec.add_zero _] at hz5
  have hs5 : OwnSame ((a.ps, proverStateBytes) :: (P ++ (X ++ pb.blocks))) st.data.dmem st5.data.dmem := fun b hb q hq ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · by_cases hlt : q.toNat < a.ps.toNat + 8
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
        have hi' : i < 288 := hi
        rw [show (a.ps + BitVec.ofNat 64 i).toNat = a.ps.toNat + i from toNat_add_ofNat _ _ (by unfold NoWrap at hpw; omega)] at hlt
        have e1 := known_word (d := st5.data) hz5 (i := i) (by omega)
        have e2 := known_word (d := st.data) (v := 0) hzw (i := i) (by omega)
        exact e1.trans e2.symm
      · exact hkeep q (fun h ↦ H.stk_blocks h ⟨_, List.mem_cons_self, hq⟩) fun h ↦ hlt h.2
    · exact hkeep q (h.kept.own_stk H hb hq) fun h' ↦ h.kept.own_ps H hb hq ((inRange_iff hpw).mpr (by omega))
  have hB5 := h.step (mid_of (own1 := P ++ (X ++ pb.blocks)) hk5 hf5 hs5 (fun _ h ↦ h) fun _ h ↦ h) (fun b hb ↦ List.mem_append_right _ hb) (by decide)
  have hrdi : reg st5.data .rdi = slot m0 recFrame 288 := (leaf_reg hl5 (r := .rdi) (v := .ptr 0 ((288 + 8 : Nat) : Int)) rfl).trans (wide_ptr hA 288)
  have hrsi : reg st5.data .rsi = a.ps := (leaf_reg hl5 (r := .rsi) (v := .ptr 1 0) rfl).trans p1
  obtain ⟨hbl, hnd⟩ := hB5.names
  refine lib_step (hdup sp) hl5.2.2.1 (duplex_pre hE hI htb hk5 (by omega) (by decide) hSd (o := 288) (by decide) hB5.state hbl hnd hrdi hrsi) hr5 fun st6 hpc6 hsp6 hq6 _ hr6 ↦ ?_
  rw [hl5.2.2.2] at hpc6
  obtain ⟨hk6, hf6, hs6, hsv6, hch, hst6⟩ := duplex_back H hAr hk5 (by omega) hSd (o := 288) (by decide) hB5.state hbl hrdi hrsi hq6 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk5.rsp hsp6)
  have hsm := holds_sample keccakF1600 hB5.holds
  have hsn : Id.run (squeeze (m := Id) keccakF1600 sp) = (challengeOf (ProverAsm.Statement.TranscriptTier.duplexed sp).state, ProverAsm.Statement.TranscriptTier.duplexed sp) :=
    ProverAsm.Transcript.X64Tier.sampled_none hsg
  rw [hsn] at hsm
  have hrr : (ps.sample keccakF1600).1 = challengeOf (ProverAsm.Statement.TranscriptTier.duplexed sp).state := by
    rw [ProverAsm.Model.Transcript.sample_fst]
    exact hsm.1
  have hf : FrSame m0 recFrame frN [(288, 312)] st.data.dmem st6.data.dmem := (hf5.trans hf6).mono (by decide)
  have hsB : OwnSame (P ++ (X ++ pb.blocks)) st.data.dmem st6.data.dmem := (hs5.sub fun _ hb ↦ List.mem_cons_of_mem _ hb).trans hs6
  refine cont st6 (ProverAsm.Statement.TranscriptTier.duplexed sp) ⟨hk6, (hB5.frame.trans (hf6.mono (L' := wroteT) (by decide))).mono (by decide), hB5.os.trans (hs6.sub fun b hb ↦ by simp [hb]), ?_, ?_⟩ hf (hsB.sub fun b hb ↦ by
      rcases List.mem_append.mp hb with hb | hb <;> simp [hb]) ?_ hpc6 (fun r hr ↦ ?_) hr6
  · rw [ProverAsm.Model.Transcript.sample_fs]; exact hsm.2
  · rw [ProverAsm.Model.Transcript.sample_proof, ProverAsm.Model.Transcript.sample_openings]; exact hst6
  · rw [hrr]; exact hch
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [(hsv6 _ rfl).trans (leaf_reg hl5 (v := .reg .rbx) rfl), (hsv6 _ rfl).trans (leaf_reg hl5 (v := .reg .r12) rfl), (hsv6 _ rfl).trans (leaf_reg hl5 (v := .reg .r14) rfl), (hsv6 _ rfl).trans (leaf_reg hl5 (v := .reg .r15) rfl)]

/-- **The message and the challenge of a round.** -/
theorem tail_send (hp : Placed recCode k) (hadd : AddScalarAbortSpec rt Sr) (hdup : DuplexSpec) (hSr : addScalarStack Sr + (recFrame + 8) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h : Way rt S σ T pool wp tb cell sc a m0 mA X recFrame P ps σ1 lines pb sp st.data) (hg : ps.fs.ground = none) (hlen : ps.proof.length + 24 < 2 ^ 61) (h7824 : FrWord m0 7824 a.ps.toNat st.data)
    (hmsg : EsAt st.data.dmem (fr m0 1168) [x0, x2]) (hpc : st.pc = Host.addrOf (k + 7954)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2 pb' sp', Way rt S σ T pool wp tb cell sc a m0 mA X recFrame P (((ps.addScalar keccakF1600 x0).addScalar keccakF1600 x2).sample keccakF1600).2 σ2 lines pb' sp' st'.data →
      FrSame m0 recFrame frN wroteS st.data.dmem st'.data.dmem → OwnSame (P ++ X) st.data.dmem st'.data.dmem →
      BytesAt st'.data.dmem (fr m0 288) (((ps.addScalar keccakF1600 x0).addScalar keccakF1600 x2).sample keccakF1600).1.toBytes → FrWord m0 960 2 st'.data → st'.pc = Host.addrOf (k + 7991) →
      (∀ r ∈ [Reg64.rbx, .r12, .r14, .r15], reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hSd : duplexStack + (recFrame + 8) ≤ S := by
    have : duplexStack ≤ addScalarStack Sr := by unfold addScalarStack; omega
    omega
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hsg : sp.ground = none := h.holds.ground.symm.trans hg
  obtain ⟨u0, u1, u2, u3, u4, u5, wu0, wu1, wu2, wu3, wu4, wu5, hmcopy⟩ := es2_words m0 hmsg
  rw [← fr_off] at wu1 wu2 wu3 wu4 wu5
  have hms := hmcopy st.data.dmem (fr m0 1168) hmsg.1 wu0 (by rw [← fr_off]; exact wu1) (by rw [← fr_off]; exact wu2) (by rw [← fr_off]; exact wu3) (by rw [← fr_off]; exact wu4) (by rw [← fr_off]; exact wu5)
  obtain ⟨y0, y1, y2, wy0, wy1, wy2, hcy⟩ := e_words m0 hms.2.1
  obtain ⟨z0, z1, z2, wz0, wz1, wz2, hcz⟩ := e_words m0 hms.2.2
  rw [← fr_off] at wy1 wy2 wz0
  rw [← fr_off, ← fr_off] at wz1 wz2
  -- To the first `add_scalar`.
  have fin : ∀ {lim : List (Nat × Nat × Nat)}, (lim.all fun p ↦ p.1 == 0 && Nat.ble (p.2.2 + 40) recFrame) = true → ∀ {es : List (BitVec 64 × Nat)} {o o' : List (BitVec 64 × Nat)} (p : Nat × Nat × Nat), p ∈ lim → (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨
      ∃ i r, p.1 = i + 1 ∧ es[i]? = some r ∧ p.2.2 ≤ r.2 ∧ ∃ c ∈ o, c ∉ o' ∧ ∀ q, InRange r.1 r.2 q → InRange c.1 c.2 q := by
    intro lim h es o o' p hp
    have := List.all_eq_true.mp h _ hp
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at this
    exact .inl this
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, y0, y1, y2, z0, z1, z2, a.ps]
  have hg17 : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  refine frame_walk H hAr h.kept hS8 hp wC oneC hg17 hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨rfl, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hp'
    refine h.kept.rsp.trans ((ptr_slot oneC hg17 0).trans ?_).symm
    simp [slot]
  · simp only [Tail.atC, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [wy0, wy1, wy2, wz0, wz1, wz2, h7824]
  have okC : writesWithin wC.S0 [(0, 0, 8), (0, 968, 976), (0, 1000, 1008), (0, 3144, 3216)] = true ∧ hasWord Tail.atC wC.S0 0 (3136 + 8) (.var 19) = true ∧ hasWord Tail.atC wC.S0 0 (3144 + 8) (.var 20) = true ∧
      hasWord Tail.atC wC.S0 0 (3152 + 8) (.var 21) = true ∧ hasWord Tail.atC wC.S0 0 (3184 + 8) (.var 22) = true ∧ hasWord Tail.atC wC.S0 0 (3192 + 8) (.var 23) = true ∧ hasWord Tail.atC wC.S0 0 (3200 + 8) (.var 24) = true ∧
      hasWord Tail.atC wC.S0 0 (960 + 8) (.lit 2) = true := by decide +kernel
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr h.kept (by omega) hS8 oneC hg17 hl1 rfl (by omega) okC.1 (by decide)
  have M1 := mid_of (own1 := P ++ (X ++ pb.blocks)) hk1 hf1 (ownSame_off hx1 (off_stack H h.kept)) (fun _ h ↦ h) (fun _ h ↦ h)
  have fw1 := fun {o : Nat} {v : Sym} (h : hasWord Tail.atC wC.S0 0 (o + 8) v = true) ↦ leaf_fr oneC hg17 hl1 h
  have rg1 := fun (r : Reg64) {v : Sym} (h : wC.S0.reg r = some v) ↦ leaf_reg hl1 h
  have rp1 := fun (r : Reg64) {o : Nat} (h : wC.S0.reg r = some (.ptr 0 ((o + 8 : Nat) : Int))) ↦ (leaf_reg hl1 h).trans (ptr_slot oneC hg17 o)
  have hB1 := h.step M1 (fun b hb ↦ List.mem_append_right _ hb) (by decide)
  have b0 : BytesAt st1.data.dmem (fr m0 3136) x0.toBytes := hcy _ _ (fw1 okC.2.1) (by rw [← fr_off]; exact fw1 (o := 3144) okC.2.2.1) (by rw [← fr_off]; exact fw1 (o := 3152) okC.2.2.2.1)
  have b2 : BytesAt st1.data.dmem (fr m0 3184) x2.toBytes := hcz _ _ (fw1 okC.2.2.2.2.1) (by rw [← fr_off]; exact fw1 (o := 3192) okC.2.2.2.2.2.1) (by rw [← fr_off]; exact fw1 (o := 3200) okC.2.2.2.2.2.2.1)
  have hx24 : ∀ x : E, x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes
  have ne : ∀ (l : List UInt8) (x : E), l ++ x.toBytes ≠ [] := fun l x h ↦ by
    have := congrArg List.length h
    rw [List.length_append, hx24, List.length_nil] at this
    omega
  have hrdi1 : reg st1.data .rdi = a.ps := rg1 .rdi (v := .var 25) rfl
  obtain ⟨nm1, nd1⟩ := hB1.names
  refine call_step (hadd σ1 sp ps.proof ps.openings _ x0 (by omega)) hl1.2.2.1
    (scalar_pre hE hI htb M1.kept (by omega) (by decide) hSr (o := 3136) (by decide) hB1.state nm1 nd1 hsg hrdi1 (rp1 .rsi (o := 3136) rfl) b0) hr1
    (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_) fun st' h1 h2 ↦ stop _ (rec_sub callee_scalar hr1 hl1.2.2.1 h1 h2)
  rw [hl1.2.2.2] at hpc2
  set ps1 := ps.addScalar keccakF1600 x0 with hps1
  have hh1 : Holds ps1.fs (ProverAsm.Statement.Transcript.observed sp x0) := by rw [hps1, ProverAsm.Model.Transcript.addScalar_fs]; exact holds_observe _ h.holds _
  have hp1 : ps1.proof = ps.proof ++ x0.toBytes := ProverAsm.Model.Transcript.addScalar_proof ..
  have ho1 : ps1.openings = ps.openings := ProverAsm.Model.Transcript.addScalar_openings ..
  obtain ⟨σ2, pb2, hB2, hf2, hs2, hsv2⟩ := hB1.grow hE hI htb hSr (by rw [hp1]; exact ne _ _) ho1 hh1 hrdi1 (by rw [hp1]; exact hq2) hsp2
  have b3 := (hf2.fr (o := 3184) (n := 24) (by decide) (by decide)).bytes (by rw [hx24]) b2
  have hg2 : ps1.fs.ground = none := (scalar_ground _ _).trans hg
  -- To the second one.
  let gT := gv st2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, a.ps]
  have hAT : WideAt m0 recFrame [] atD gT := rfl
  refine seg_walk H hS8 hp hB2.kept wD hAT none_extra hpc2 (fun p hp' ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ hr2 ⟨fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · simp only [atD, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr ((hsv2 .r13 rfl).trans (rg1 .r13 (v := .var 25) rfl)))
    · exact .inr (.inl ⟨3184, rfl, (hsv2 .rbp rfl).trans (rp1 .rbp (o := 3184) rfl)⟩)
  obtain ⟨M3, -, rg3, rp3⟩ := seg_leaf (own1 := P ++ (X ++ pb2.blocks)) H hAr hS8 hB2.kept hAT none_extra (fun _ h ↦ h) hl3 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (fin (by decide))
  have hB3 := hB2.step M3 (fun b hb ↦ List.mem_append_right _ hb) (by decide)
  have b4 := (M3.frame.fr (o := 3184) (n := 24) (by decide) (by decide)).bytes (by rw [hx24]) b3
  have hrdi3 : reg st3.data .rdi = a.ps := rg3 .rdi (v := .var 19) rfl
  obtain ⟨nm3, nd3⟩ := hB3.names
  refine call_step (hadd σ2 _ ps1.proof ps1.openings _ x2 (by rw [hp1, List.length_append, hx24]; omega)) hl3.2.2.1
    (scalar_pre hE hI htb M3.kept (by omega) (by decide) hSr (o := 3184) (by decide) hB3.state nm3 nd3 (hB3.holds.ground.symm.trans hg2) hrdi3 (rp3 .rsi (o := 3184) rfl) b4) hr3
    (fun st4 hpc4 hsp4 hq4 hr4 ↦ ?_) fun st' h1 h2 ↦ stop _ (rec_sub callee_scalar hr3 hl3.2.2.1 h1 h2)
  rw [hl3.2.2.2] at hpc4
  set ps2 := ps1.addScalar keccakF1600 x2 with hps2
  have hh2 : Holds ps2.fs (ProverAsm.Statement.Transcript.observed (ProverAsm.Statement.Transcript.observed sp x0) x2) := by rw [hps2, ProverAsm.Model.Transcript.addScalar_fs]; exact holds_observe _ hh1 _
  have hp2 : ps2.proof = ps1.proof ++ x2.toBytes := ProverAsm.Model.Transcript.addScalar_proof ..
  have ho2 : ps2.openings = ps1.openings := ProverAsm.Model.Transcript.addScalar_openings ..
  obtain ⟨σ4, pb4, hB4, hf4, hs4, hsv4⟩ := hB3.grow hE hI htb hSr (by rw [hp2]; exact ne _ _) ho2 hh2 hrdi3 (by rw [hp2]; exact hq4) hsp4
  refine tail_draw hp hdup hSd hE hI htb hB4 ((scalar_ground _ _).trans hg2) ((hsv4 .r13 rfl).trans (rg3 .r13 (v := .var 19) rfl)) hpc4 hr4 fun st5 sp5 hB5 hf5 hs5 hch hpc5 hrg5 hr5 ↦ ?_
  have sub : ∀ {b : BitVec 64 × Nat} {Y : List (BitVec 64 × Nat)}, b ∈ P ++ X → b ∈ P ++ (X ++ Y) := fun hb ↦ by rcases List.mem_append.mp hb with hb | hb <;> simp [hb]
  have w960 : FrWord m0 960 2 st5.data := (((hf2.trans M3.frame).trans hf4).trans hf5).frWord (fw1 (o := 960) (v := .lit 2) okC.2.2.2.2.2.2.2) (by decide) (by decide)
  refine cont st5 σ4 pb4 sp5 hB5 (((((M1.frame.trans hf2).trans M3.frame).trans hf4).trans hf5).mono (by decide)) ((((M1.same.sub fun _ ↦ sub).trans hs2).trans (M3.same.sub fun _ ↦ sub)).trans hs4 |>.trans hs5) hch w960 hpc5 (fun r hr ↦ ?_) hr5
  refine (hrg5 r hr).trans ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  exacts [(hsv4 .rbx rfl).trans ((rg3 .rbx (v := .reg .rbx) rfl).trans ((hsv2 .rbx rfl).trans (rg1 .rbx (v := .reg .rbx) rfl))),
    (hsv4 .r12 rfl).trans ((rg3 .r12 (v := .reg .r12) rfl).trans ((hsv2 .r12 rfl).trans (rg1 .r12 (v := .reg .r12) rfl))),
    (hsv4 .r14 rfl).trans ((rg3 .r14 (v := .reg .r14) rfl).trans ((hsv2 .r14 rfl).trans (rg1 .r14 (v := .reg .r14) rfl))),
    (hsv4 .r15 rfl).trans ((rg3 .r15 (v := .reg .r15) rfl).trans ((hsv2 .r15 rfl).trans (rg1 .r15 (v := .reg .r15) rfl)))]

end

#guard_axioms tail_send

end

end ProverAsm.Whir.Rec.Tail
