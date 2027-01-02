module

public import ProverAsm.Whir.Rec.Last.Edges
import ProverAsm.Whir.Rec.Grind.Levels
import ProverAsm.Whir.Rec.Grind.Model
import ProverAsm.Heavy

/-!
# The last level sends its polynomial, grinds and draws its queries (x86-64)

`last_queried`: from the end of the last level's rounds (directive 7680, `AtLast`) each run comes to the return of the sampler (directive 7712, `AtLastQueried`), in the model's state after the level's
queries; or, where the search finds no nonce and the model has no state, to the no-nonce return (directive 8212); or the process ends at a refused allocation inside `add_scalar`, `grind` or the sampler.
-/

namespace ProverAsm.Whir.Rec.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Grind
open ProverAsm.Statement.TranscriptTier (grindStack addScalarStack)
open ProverAsm.Transcript.X64Tier.Callees (GrindAllocOffSpec)
open ProverAsm.Transcript.X64Tier.SampleQueries (CallSpec)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Transcript (Holds)
open ProverAsm.Model.Whir.Recursive (LevelState roundsAt lastSent lastQueries)

@[expose] public section

variable [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (W : Array E) (m0 : MachineData) (i : Nat)
  (level : Whir.Level) (before : LevelState) (st : MachineState)

/-- **The last level's queries are drawn**: the machine is at the sampler's return, in the model's state; the span at 400 is of no subscriber. -/
def LastQueried : Prop :=
  st.pc = Host.addrOf (k + 7712) ∧ FrWord m0 400 2 st.data ∧ ∃ σ' own s' qs, lastQueries keccakF1600 a.levels (recStart a W) i = some (s', qs) ∧
    AtLastQueried rt S σ T pool wp tb cell sc a m0 σ' own i level before s' qs st.data

/-- **The last level finds no nonce**: the model has no state, and the machine is at the no-nonce return, BPL one, with all that the level holds and the model's transcript `s.ps` where it calls `grind`. -/
def NoNonceLast : Prop :=
  st.pc = Host.addrOf (k + 8212) ∧ lastQueries keccakF1600 a.levels (recStart a W) i = none ∧ (reg st.data .rbp).setWidth 8 = 1 ∧ FrWord m0 400 2 st.data ∧ ∃ σ' own s,
    lastSent keccakF1600 a.levels (recStart a W) i = some s ∧ s.ps.grind keccakF1600 Whir.queryGrindingBits = none ∧
      RecBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 i st.data) i s st.data ∧ RecOpened a m0 own i level before (2 ^ (s.mu + level.logInvRate)) st.data

end

public section

variable [Host] {rt : Runtime} {S Sr Sg Ns : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData}
  {own : List (BitVec 64 × Nat)} {k i : Nat} {level : Whir.Level} {before s : LevelState} {s0 st : MachineState}

/-- **From the end of the last level's rounds to its queries.** Conditions not shown together: no example state is given here. -/
theorem last_queried (hp : Placed recCode k) (hadd : ScalarSpec rt Sr) (hG : GrindAllocOffSpec rt Sg tb cell sc.off) (hSa : CallSpec rt Ns) (hnA : addScalarStack Sr + (recFrame + 8) ≤ S)
    (hnG : grindStack Sg + (recFrame + 8) ≤ S) (hnS : Ns + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hv : a.levels[i]? = some level) (hc : roundsAt keccakF1600 a.levels (recStart a W) i = some s) (hsz : s.p.size = 2 ^ s.mu) (hlen : s.ps.proof.length < 2 ^ 60 + 2 ^ 20)
    (h : AtLast rt S σ T pool wp tb cell sc a m0 σ' own i level before s st.data) (hpc : st.pc = Host.addrOf (k + 7680)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ LastQueried k rt S σ T pool wp tb cell sc a W m0 i level before st' ∨ NoNonceLast k rt S σ T pool wp tb cell sc a W m0 i level before st' ∨
      StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  have hladder : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  have hi : i ≠ 0 := Nat.ne_of_gt h.pos
  obtain ⟨m1, m2, f0, q0, q1, r1, r2⟩ := roundsAt_sizes (start := recStart a W) hc hladder hv
  have hll : a.levels.length ≤ 64 := ProverAsm.Model.Whir.Recursive.ladder_length hladder
  have hpl : s.p.toList.length = 2 ^ s.mu := by rw [Array.length_toList, hsz]
  have hpm : 2 ^ s.mu < 2 ^ 31 := Nat.pow_lt_pow_right (by decide) m2
  have hp0 : 0 < 2 ^ s.mu := Nat.two_pow_pos _
  -- the model
  have hsent : lastSent keccakF1600 a.levels (recStart a W) i = some { s with ps := sent keccakF1600 s.p.toList s.ps } := by
    rw [lastSent, hc, Option.bind_some, play_sent]
    rfl
  have hg0 : (sent keccakF1600 s.p.toList s.ps).fs.ground = none := lastSent_ground hsent hv f0
  have hg1 : s.ps.fs.ground = none := roundsAt_ground hc hv f0
  -- the walk to the loop
  obtain ⟨sp, hsp, B⟩ := SpBase.of_base h.base
  have hP : LastPiece rt S σ T pool wp tb cell sc a m0 i level before s σ' own [] sp s.ps.proof st.data := ⟨by rw [List.append_nil]; exact B, h.opened, h.sizeAt, h.reg12, h.tag⟩
  obtain ⟨lines, hk0⟩ := B.kept
  obtain ⟨pb, hps, hbl, hnd, hA⟩ := hP.base.transcript
  obtain ⟨⟨ptr, ⟨hv0, he⟩, hh⟩, -⟩ := B.tables
  obtain ⟨cap, -, h8, -⟩ := hv0
  rw [← fr_off] at h8
  have hpoly : FrWord m0 504 ptr.toNat st.data := ProverAsm.Bus.X64.wordAt_of_usizeAt h8
  let g := ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [ptr]
  have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  refine frame_walk H hAr hk0 hS hp wA oneA hg hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨trivial, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hp'
    refine hk0.rsp.trans ((ptr_slot oneA hg 0).trans ?_).symm
    simp [slot]
  · obtain rfl := List.mem_singleton.mp hw
    exact hpoly
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := wA_ok
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := recFrame) (o := 8) H hAr hk0 (by omega) hS oneA hg hl1 o2 (by omega) o1 (by decide)
  obtain ⟨hs1, hps1⟩ := off_step H hk0 hx1 hbl hps
  have h15 : reg st1.data .r15 = BitVec.ofNat 64 (24 * 2 ^ s.mu) := by
    refine (leaf_reg hl1 o5).trans ?_
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (reg st.data .r15) 8#64) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (reg st.data .r15) 8#64) 2#64) = _
    have e : reg st.data .r15 = BitVec.ofNat 64 (2 ^ s.mu) := by rw [← h.size, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hmul : ∀ x y : BitVec 64, BinOp.apply .mul .W64 x y = x * y := fun x y ↦ by simp [BinOp.apply]
    rw [add_eval, hmul, hmul, e]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  obtain ⟨x, xs, hxs⟩ : ∃ x xs, s.p.toList = x :: xs := List.exists_cons_of_length_pos (by omega)
  have hxl : xs.length + 1 = 2 ^ s.mu := by rw [← hpl, hxs]; rfl
  have hSd : Sending rt S σ T pool wp tb cell sc a m0 i level before s ptr 0 (xs.length + 1) s.ps st1.data :=
    ⟨⟨σ', own, sp, hsp, hP.step hi r1 ⟨lines, hk1⟩ hf1 (by decide) hs1 (fun _ h ↦ h) (fun _ h _ ↦ h) ⟨pb, hps1, hbl, hnd, hA⟩ fun r hr ↦ leaf_reg hl1 (keepsR o6 hr)⟩, hg1,
      by rw [show reg st1.data .r13 = reg st.data .rsi from leaf_reg hl1 o4]; exact h.rsi, hf1.frWord hpoly (by decide) (by decide), (leaf_reg hl1 o3).trans (BitVec.add_zero _).symm, by rw [h15, hxl], leaf_fr oneA hg hl1 o7⟩
  have hsl : (sent keccakF1600 s.p.toList s.ps).proof.length < 2 ^ 61 := by
    rw [sent_proof, hpl]
    omega
  refine send_loop hp hadd hnA hE hI htb hi r1 (fun st' hs ↦ .inr (.inr hs)) xs x 0 s.ps st1 hxs (by omega) hSd hl1.2.2 hr1 fun st2 j' hpc2 hS2 hr2 ↦ ?_
  rw [← hxs] at hS2
  refine last_grind hp hG hnG hE hI htb hi r1 hsl hS2 hpc2 hr2 (fun st3 sp3 hsp3 hpc3 hr3 hres ↦ ?_) fun st' hs ↦ .inr (.inr hs)
  rcases hres with ⟨hf, hal, hP3⟩ | ⟨y, hf, hal, hP3⟩
  · -- no nonce
    exact last_exit hp hS hE hI htb hv h.last (by omega) (by omega) hi r1 hP3 hpc3 hal hr3 fun st4 hpc4 hbp hspan ⟨σ4, own4, hP4⟩ _ ↦ by
      have hB := hP4.base.base hsp3 rfl (sent_openings _ _)
      rw [List.append_nil] at hB
      exact .done _ (.inr (.inl ⟨hpc4, lastQueries_none hv hsent hsp3 hf, hbp, hspan, σ4, own4, _, hsent, grind_none hsp3 hf, hB, hP4.opened⟩))
  refine last_sample hp hSa hnS hE hI htb hv h.last q0 (by omega) (by omega) hi r1 (by omega) hP3 hpc3 hal hr3 (fun st4 σ4 own4 qs sp4 q hd hql hpc4 hbx hP4 hvq hhq w400 hr4 ↦ ?_) fun st' hs ↦ .inr (.inr hs)
  obtain ⟨ps, hqs, hh4, hpf, hop⟩ := lastQueries_of hv hsent hsp3 hf (by show s.mu + level.logInvRate ≤ 64; omega) hd
  have hqb : frBuf m0 136 144 st4.data = [q] := by
    unfold frBuf
    rw [show fr m0 144 = off (fr m0 136) 8 from fr_off 136 8, bufAt_vec (by omega) hvq.1]
  have hB := hP4.base.base hh4 hpf (hop.trans (sent_openings _ _))
  rw [← hqb] at hB
  exact .done _ (.inl ⟨hpc4, w400, σ4, own4, _, qs, hqs, hB, hP4.opened, h.pos, h.last, hP4.sizeAt, ⟨q, hvq, hhq⟩, hP4.tag, hbx⟩)

end

#guard_axioms last_queried

end ProverAsm.Whir.Rec.Last
