module

public import ProverAsm.Whir.Rec.Last.Piece
public import ProverAsm.Whir.Rec.Last.Cuts
import ProverAsm.Whir.Rec.Grind.Ground
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# The last level sends the folded polynomial (7680 to 7692)

- `Sending`: the state in the loop: `ptr` is the polynomial's buffer, `j` the scalar whose turn it is, `left` the scalars from there to the end, as R15 counts them; the span at 400 is of no subscriber.
- `send_one`: one call of `add_scalar`. `send_loop`: all scalars.
-/

namespace ProverAsm.Whir.Rec.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Grind
open ProverAsm.Statement.TranscriptTier (AddScalarPre AddScalarPost addScalarSym addScalarStack)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)
open ProverAsm.Model.Transcript (Holds ProverState)
open ProverX64V3Clmul.Runtime (SpecOrAbort)

@[expose] public section

/-- **`add_scalar`**, its one end besides the return a refused allocation, for a proof shorter than `2 ^ 61` bytes. -/
def ScalarSpec [Host] (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ σ sp proof openings h x, proof.length < 2 ^ 61 → SpecOrAbort (Kraken.label! addScalarSym) (AddScalarPre rt Sr σ sp proof openings h x) (AddScalarPost rt Sr σ sp proof openings h x)

/-- **The state in the loop.** -/
structure Sending [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (i : Nat) (level : Whir.Level)
    (before s : LevelState) (ptr : BitVec 64) (j left : Nat) (ps : ProverState) (m : MachineData) : Prop where
  piece : ∃ σ' own sp, Holds ps.fs sp ∧ LastPiece rt S σ T pool wp tb cell sc a m0 i level before s σ' own [] sp ps.proof m
  ground : ps.fs.ground = none
  r13 : (reg m .r13).toNat = 2 ^ (s.mu + level.logInvRate)
  poly : FrWord m0 504 ptr.toNat m
  rbx : reg m .rbx = off ptr (24 * j)
  r15 : reg m .r15 = BitVec.ofNat 64 (24 * left)
  span : FrWord m0 400 2 m

end

public section

theorem oneA : OneRegion cA recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩
theorem oneB : OneRegion cB recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩
theorem oneC : OneRegion cC recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩

theorem scalar_mem : addScalarSym ∈ recCallees := callee_of_site 7691 (by decide +kernel) (by decide +kernel)

theorem keepsR {S : SState} {rs : List Reg64} (h : keepsRegs S rs = true) {r : Reg64} (hr : r ∈ rs) : S.reg r = some (.reg r) := by simpa using List.all_eq_true.mp h r hr

theorem add_eval (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply]

/-- The address of the `ProverState` in the frame, as the walks read it. -/
theorem ps_word [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {m0 m : MachineData} {own : List (BitVec 64 × Nat)}
    (hk : RecKept rt S σ T pool wp tb cell sc a m0 σ' own m) (h : RecFixed a m0 m) : FrWord m0 7824 a.ps.toNat m := by
  obtain ⟨_, hk⟩ := hk
  have := h.words (7824, a.ps.toNat) (by simp [recFixed])
  rw [hk.rsp] at this
  exact this

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData}
  {own : List (BitVec 64 × Nat)} {k i j left : Nat} {level : Whir.Level} {before s : LevelState} {ptr : BitVec 64} {ps : ProverState} {x : E} {s0 st : MachineState} {R : MachineState → Prop}

/-- **The polynomial's buffer**, held, named by the cut and none of the `ProverState`'s. -/
theorem poly_block {qb : List (BitVec 64)} {sp : Sponge} {pf : List UInt8} {pb : ProverAsm.Statement.Whir.PsBufs} (h : LastPiece rt S σ T pool wp tb cell sc a m0 i level before s σ' own qb sp pf st.data)
    (hp : FrWord m0 504 ptr.toNat st.data) (hl : 0 < s.p.toList.length) (hnd : ((levelBufs m0 st.data ++ (openedBufs a m0 i st.data ++ qb)) ++ pb.blocks.map (·.1)).Nodup) :
    ∃ n, (ptr, n) ∈ own ∧ 24 * s.p.toList.length ≤ n ∧ ptr ∉ pb.blocks.map (·.1) ∧ ProverAsm.Statement.Bus.EsAt st.data.dmem ptr s.p.toList := by
  obtain ⟨⟨q, ⟨hv, he⟩, hh⟩, -⟩ := h.base.tables
  obtain rfl : q = ptr := by
    obtain ⟨_, -, h8, -⟩ := hv
    rw [← fr_off] at h8
    exact BitVec.eq_of_toNat_eq ((usize_word h8).symm.trans hp.2)
  rcases hh with h0 | ⟨b, hb, rfl, hn⟩
  · omega
  refine ⟨b.2, hb, hn, fun hm ↦ ?_, he⟩
  refine (List.nodup_append.mp hnd).2.2 _ (List.mem_append_left _ ?_) _ hm rfl
  unfold levelBufs frBuf
  rw [show fr m0 504 = off (fr m0 496) 8 from fr_off 496 8, bufAt_vec hl hv]
  simp

/-- **One scalar**: from the loop's head to the return of `add_scalar`. -/
theorem send_one (hp : Placed recCode k) (hadd : ScalarSpec rt Sr) (hn : addScalarStack Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0)
    (htb : sc.tbs 0 = tb) (hi : i ≠ 0) (h1 : 1 ≤ level.logInvRate) (hlen : ps.proof.length < 2 ^ 61) (hx : s.p.toList[j]? = some x)
    (h : Sending rt S σ T pool wp tb cell sc a m0 i level before s ptr j left ps st.data) (hpc : st.pc = Host.addrOf (k + 7687)) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 7692) → Sending rt S σ T pool wp tb cell sc a m0 i level before s ptr j left (ps.addScalar keccakF1600 x) st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨σ', own, sp, hsp, hP⟩ := h.piece
  obtain ⟨lines, hk0⟩ := hP.base.kept
  obtain ⟨pb, hps, hbl, hnd, hA⟩ := hP.base.transcript
  have hnb : (pb.blocks.map (·.1)).Nodup := (List.nodup_append.mp hnd).2.1
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨n, hb, hbn, hpb, he⟩ := poly_block hP h.poly (by omega) hnd
  let g := ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [a.ps]
  have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  refine frame_walk H hAr hk0 hS hp wB oneB hg hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨rfl, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hp'
    refine hk0.rsp.trans ((ptr_slot oneB hg 0).trans ?_).symm
    simp [slot]
  · obtain rfl := List.mem_singleton.mp hw
    exact ps_word ⟨lines, hk0⟩ hP.base.fixed
  obtain ⟨o1, o2, o3, o4, o5⟩ := wB_ok
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hk0 (by omega) hS oneB hg hl1 o2 (by omega) o1 (by decide)
  obtain ⟨hs1, hps1⟩ := off_step H hk0 hx1 hbl hps
  have he1 : ProverAsm.Statement.Bus.EsAt st1.data.dmem ptr s.p.toList := (Eqs.ofOwn hs1 (.inr ⟨_, hb, rfl, hbn⟩)).es he
  obtain ⟨hxb, hjn⟩ := es_get he1 hx
  have hdi : reg st1.data .rdi = a.ps := leaf_reg hl1 o3
  have hsi : reg st1.data .rsi = off ptr (24 * j) := (leaf_reg hl1 o4).trans h.rbx
  refine call_step (hadd σ' sp ps.proof s.ps.openings (heapOf pb) x hlen) hl1.2.2.1
    (scalar_pre_held hE hI htb hk1 (by omega) (by decide) hn hb (by omega) hpb hps1 hbl hnb (hsp.ground.symm.trans h.ground) hdi hsi hxb) hr1 (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_)
    fun st' h1 h2 ↦ stop _ (rec_sub scalar_mem hr1 hl1.2.2.1 h1 h2)
  rw [hl1.2.2.2] at hpc2
  have hne : ps.proof ++ x.toBytes ≠ [] := fun h0 ↦ by
    have := congrArg List.length h0
    rw [List.length_append, List.length_nil] at this
    have h24 : x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes x
    omega
  obtain ⟨σ2, v, hk2, hf2, hs2, hsv, hvb, hst⟩ := grown_back (f' := recFrame) H hAr hk1 (by omega) hn hps1 hbl hne hdi hq2 (rsp_back hk1.rsp hsp2)
  have hreg : ∀ r ∈ [Reg64.r12, .r14, .rbx, .r13, .r15], reg st2.data r = reg st.data r := fun r hr ↦ by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (hsv r hc).trans (leaf_reg hl1 (keepsR o5 hr))
  have hP2 := hP.grown hi h1 hps hbl hnd hA hs1 hf1 (by decide) hk2 hf2 hs2 hvb hst fun r hr ↦ hreg r (List.mem_append_left [Reg64.rbx, Reg64.r13, Reg64.r15] hr)
  have hh : Holds (ps.addScalar keccakF1600 x).fs (ProverAsm.Statement.Transcript.observed sp x) := by
    rw [ProverAsm.Model.Transcript.addScalar_fs]
    exact ProverAsm.Model.Transcript.holds_observe _ hsp x
  have hP3 : LastPiece rt S σ T pool wp tb cell sc a m0 i level before s σ2 (without own ((hdrOf pb.proof).block 1) ++ v.block 1) [] (ProverAsm.Statement.Transcript.observed sp x)
      (ps.addScalar keccakF1600 x).proof st2.data := by
    rw [ProverAsm.Model.Transcript.addScalar_proof]
    exact hP2
  refine cont st2 hpc2 ⟨⟨σ2, _, _, hh, hP3⟩, ?_, ?_, (hf1.trans hf2).frWord h.poly (by decide) (by decide), ?_, ?_, (hf1.trans hf2).frWord h.span (by decide) (by decide)⟩ hr2
  · rw [addScalar_ground]
    exact h.ground
  · rw [hreg .r13 (by simp)]; exact h.r13
  · rw [hreg .rbx (by simp)]; exact h.rbx
  · rw [hreg .r15 (by simp)]; exact h.r15

/-- **All scalars from the `j`th**: to the return of the last call of `add_scalar`. -/
theorem send_loop (hp : Placed recCode k) (hadd : ScalarSpec rt Sr) (hn : addScalarStack Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0)
    (htb : sc.tbs 0 = tb) (hi : i ≠ 0) (h1 : 1 ≤ level.logInvRate) (stop : ∀ st', StageStop (recStage k) s0 st' → R st') :
    ∀ (xs : List E) (x : E) (j : Nat) (ps : ProverState) (st : MachineState), s.p.toList.drop j = x :: xs → ps.proof.length + 24 * (xs.length + 1) < 2 ^ 61 →
      Sending rt S σ T pool wp tb cell sc a m0 i level before s ptr j (xs.length + 1) ps st.data → st.pc = Host.addrOf (k + 7687) → Reaches s0 st →
      (∀ st' j', st'.pc = Host.addrOf (k + 7692) → Sending rt S σ T pool wp tb cell sc a m0 i level before s ptr j' 1 (sent keccakF1600 (x :: xs) ps) st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  intro xs
  induction xs with
  | nil =>
    intro x j ps st hd hlen h hpc hr cont
    have hx : s.p.toList[j]? = some x := by rw [← List.head?_drop, hd]; rfl
    exact send_one hp hadd hn hE hI htb hi h1 (by omega) hx h hpc hr (fun st' hpc' h' hr' ↦ cont st' j hpc' h' hr') stop
  | cons y ys ih =>
    intro x j ps st hd hlen h hpc hr cont
    have hx : s.p.toList[j]? = some x := by rw [← List.head?_drop, hd]; rfl
    have hys : ys.length + 2 ≤ s.p.toList.length := by
      have := congrArg List.length hd
      rw [List.length_drop, List.length_cons, List.length_cons] at this
      omega
    rw [List.length_cons] at hlen h
    refine send_one hp hadd hn hE hI htb hi h1 (by omega) hx h hpc hr (fun st1 hpc1 h' hr1 ↦ ?_) stop
    obtain ⟨σ', own, sp, hsp, hP⟩ := h'.piece
    obtain ⟨lines, hk0⟩ := hP.base.kept
    obtain ⟨pb, hps, hbl, hnd, hA⟩ := hP.base.transcript
    let g := ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [a.ps, BitVec.ofNat 64 (24 * (ys.length + 1 + 1))]
    have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
    have hdec : (18446744073709551592#64 + BitVec.ofNat 64 (24 * (ys.length + 1 + 1)) : BitVec 64) = BitVec.ofNat 64 (24 * (ys.length + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hev : (Sym.bin .add .W64 (.lit 18446744073709551592) (.var 19)).eval (cC.envAt k g st1.data) = BitVec.ofNat 64 (24 * (ys.length + 1)) := (add_eval _ _).trans hdec
    refine frame_walk H hAr hk0 hS hp wC oneC hg hpc1 (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨trivial, rfl, trivial⟩ hr1 ⟨fun st2 hl2 hr2 ↦ ?_, fun st2 hl2 _ ↦ ?_, trivial⟩
    · simp only [cC, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · refine hk0.rsp.trans ((ptr_slot oneC hg 0).trans ?_).symm
        simp [slot]
      · exact h'.r15
    · obtain rfl := List.mem_singleton.mp hw
      exact ps_word ⟨lines, hk0⟩ hP.base.fixed
    · obtain ⟨o1, o2, o3, o4, o5, -⟩ := wC_ok
      obtain ⟨hk2, hf2, hx2⟩ := frame_leaf (f' := recFrame) (o := 8) H hAr hk0 (by omega) hS oneC hg hl2 o2 (by omega) o1 (by decide)
      obtain ⟨hs2, hps2⟩ := off_step H hk0 hx2 hbl hps
      refine ih y (j + 1) (ps.addScalar keccakF1600 x) st2 ?_ ?_ ⟨⟨σ', own, sp, hsp, ?_⟩, h'.ground, ?_, hf2.frWord h'.poly (by decide) (by decide), ?_, ?_, hf2.frWord h'.span (by decide) (by decide)⟩ hl2.2.2 hr2 cont
      · rw [← List.drop_drop, hd]
        rfl
      · have h24 : x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes x
        rw [ProverAsm.Model.Transcript.addScalar_proof, List.length_append]
        omega
      · exact hP.step hi h1 ⟨lines, hk2⟩ hf2 (by decide) hs2 (fun _ h ↦ h) (fun _ h _ ↦ h) ⟨pb, hps2, hbl, hnd, hA⟩ fun r hr ↦ leaf_reg hl2 (keepsR o5 (List.mem_append_left [Reg64.r13] hr))
      · rw [show reg st2.data .r13 = reg st1.data .r13 from leaf_reg hl2 (keepsR o5 (by simp))]
        exact h'.r13
      · refine (leaf_reg hl2 o3).trans ((add_eval _ _).trans ?_)
        show 24#64 + reg st1.data .rbx = _
        rw [h'.rbx, off, off, BitVec.add_comm, BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add, Nat.mul_add]
      · exact (leaf_reg hl2 o4).trans hev
    · -- scalars are left
      exfalso
      have hc := hl2.2.1.1
      simp only [SBool.eval, hev, CmpOp.apply, low_W64] at hc
      have h0 : BitVec.ofNat 64 (24 * (ys.length + 1)) = 0#64 := by simpa [Sym.eval] using hc
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this

end

end ProverAsm.Whir.Rec.Last
