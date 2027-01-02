module

public import ProverAsm.Whir.Rec.Commit.SumValue
public import ProverAsm.Whir.Rec.Commit.SumEnd
public import ProverAsm.Whir.Rec.Commit.Send
import ProverAsm.Whir.Open.Free

/-!
# A level's next commitment: the out-of-domain value (directives 2842 to 3209, x86-64)

`value_all`: from the equality table's end to the call of `grind`: the slots' block is allocated, set to zero, filled by the job, added up and freed; the value is observed and sent.
The process ends before only if the allocation is refused.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.TranscriptTier (VecHdr PsHeap rcSize PsCallPre observeSym ObserveSpec ObservePre ObservePost observeStack)
open ProverAsm.Statement.Transcript (observed)
open ProverAsm.Contract.Bus.BalanceCallees (sendLabel SendPre SendPost)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open ProverAsm.Statement.Whir (PsBufs proverStateBytes)
open ProverAsm.Whir.Open (itAt)
open ProverAsm.Whir.X64.RecDrain (OptEAt tabA)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the stretch writes. -/
def frsV : List (Nat × Nat) := frsB ++ lim58J ++ frOf [(0, 0, 8)] ++ frsE

end

public section

section
variable [Host] {rt : Runtime} {S Sd Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k kt : Nat} {s0 st : MachineState} {s : LevelState} {z : List E}

theorem VecHeld.keep {d d' : DataMem} {v : BitVec 64} {xs : List E} (h : VecHeld own d v xs) (hv : ∀ i < 24, d'.get? (v + BitVec.ofNat 64 i) = d.get? (v + BitVec.ofNat 64 i)) (hs : OwnSame own d d') : VecHeld own d' v xs := by
  obtain ⟨ptr, ⟨⟨cap, v1, v2, v3, v4⟩, e1, e2⟩, hp⟩ := h
  have u : ∀ {o n : Nat}, o + 8 ≤ 24 → UsizeAt d (off v o) n → UsizeAt d' (off v o) n := fun {o n} ho h ↦ ⟨h.1, fun i hi ↦ by
    have hi8 : i < 8 := hi
    refine Eq.trans ?_ (h.2 i hi)
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hv _ (by omega)⟩
  have u0 : UsizeAt d' v cap := by
    have := u (o := 0) (n := cap) (by decide) (by rwa [show off v 0 = v from BitVec.add_zero _])
    rwa [show off v 0 = v from BitVec.add_zero _] at this
  refine ⟨ptr, ⟨⟨cap, u0, u (by decide) v2, u (by decide) v3, v4⟩, e1, fun i hi ↦ Eq.trans ?_ (e2 i hi)⟩, hp⟩
  rw [es_length] at hi
  rcases hp with h0 | ⟨b, hb, rfl, hn⟩
  · omega
  · exact hs b hb _ (Nat.lt_of_lt_of_le (inRange_lt' hi) hn)

/-- **The out-of-domain value of a level** (directives 2842 to 3209): computed, observed and sent. -/
theorem value_all (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h16 : (tabA : BitVec 64).toNat % 16 = 0) (hhole : HoleOff rt) (hp : Placed recCode k)
    (hpt : Placed ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1.code kt) (hplt : PltJmp "__tls_get_addr") (htls : TlsGetAddrSpec rt Sr tb) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hmem : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr) (hobs : ObserveSpec)
    (hsend : ∀ σ sp proof openings h bs, SpecOrAbort (Kraken.label! sendLabel) (SendPre rt Sr σ sp proof openings h bs) (SendPost rt Sr σ sp proof openings h bs)) (hSo : observeStack + (recFrame + 8) ≤ S)
    (hbud : rt.budget + 112 ≤ Sd) (hSr : Sr + 112 ≤ Sd) (hS : Sd + drainFrame + 8 + recFrame ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data)
    (hsz : s.p.size = (eqTable z).size) (hp0 : 0 < s.p.size) (hp56 : s.p.size < 2 ^ 56) (w512 : FrWord m0 512 s.p.size st.data) (w8 : FrWord m0 8 (itAt tb).toNat st.data) (w7824 : FrWord m0 7824 a.ps.toNat st.data)
    (hP : VecHeld own st.data.dmem (fr m0 496) s.p.toList) (hQ : VecHeld own st.data.dmem (fr m0 2104) (eqTable z).toList)
    {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {pb : PsBufs}
    (hps : ProverAsm.Statement.Whir.ProverStateAt st.data.dmem a.ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hnd : (pb.blocks.map (·.1)).Nodup) (hg : sp.ground = none)
    (hpc : st.pc = Host.addrOf (k + 2842)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (l'' : Nat → BitVec 64 × Nat) (v : VecHdr),
      CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' l'' (without own ((hdrOf pb.proof).block 1) ++ v.block 1) st'.data →
      FrSame m0 recFrame frN frsV st.data.dmem st'.data.dmem → OwnSame (without own ((hdrOf pb.proof).block 1)) st.data.dmem st'.data.dmem → st'.pc = Host.addrOf (k + 3209) →
      reg st'.data .rdi = a.ps → reg st'.data .r14 = BitVec.ofNat 64 (eWord (oodSent s z) 0) → reg st'.data .r13 = BitVec.ofNat 64 (eWord (oodSent s z) 2) → FrWord m0 1944 (eWord (oodSent s z) 1) st'.data →
      reg st'.data .r15 = fr m0 3136 → reg st'.data .r12 = 1 → reg st'.data .rbx = fr m0 336 → (withProof pb v).blocks = v.block 1 ++ pb.blocks.drop ((hdrOf pb.proof).block 1).length →
      ProverAsm.Statement.Whir.ProverStateAt st'.data.dmem a.ps (observed sp (oodSent s z)) (proof ++ (oodSent s z).toBytes) openings (withProof pb v) → Reaches s0 st' → R st') :
    Eventually (step1 Host.exe) R st := by
  have hT : T < 2 ^ 56 := hE.few.2.2
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hl : s.p.toList.length = s.p.size := Array.length_toList
  refine slots_block hE hI htb hp hmem (by omega) hk w512 hpc hr stop fun st1 σ1 buf hM1 hnew hal hg1 hT1 hpc1 hr1 ↦ ?_
  have h0 : 0 < T := by
    obtain ⟨⟨_, _, -, -, -, -, h1⟩, -⟩ := topo_readOk (home_of hE hI htb) (args_of hE hI) hk
    exact h1
  refine slots_zero (home_of hE hI htb) (args_of hE hI) (by omega) hp hnew hT h0 hM1 hg1 hT1 hpc1 hr1 fun st2 hZ hpc2 hr2 ↦ ?_
  have keep : ∀ {o xs}, VecHeld own st.data.dmem (fr m0 o) xs → clear frsB o 24 = true → o + 24 ≤ frN → VecHeld own st2.data.dmem (fr m0 o) xs := fun h hc ho ↦ VecHeld.keep h (fun i hi ↦ hZ.mid.frame.byte hc ho hi) hZ.mid.same
  refine slots_run hE hI htb h16 hhole hp hpt hplt htls hd hbud hSr hS (hl ▸ hZ) hnew hal (hZ.mid.word w8 (by decide) (by decide)) (keep hP (by decide) (by decide)) (keep hQ (by decide) (by decide)) (by simp [hsz]) (by omega) (by omega) h0 hpc2 hr2
    fun st3 σ3 l3 hM3 hsum hf3 r14 r15 hpc3 hr3 ↦ ?_
  obtain ⟨vs, v1, v2⟩ := slots_ood hsum hsz
  have hb : (buf, 128 * T) ∈ (buf, 128 * T) :: own := List.mem_cons_self
  refine slots_sum hE hI htb hp hfree (by omega) hb h0 (by omega) (fun i hi ↦ ⟨v1 i hi, fun j hj ↦ ?_⟩) hM3.kept r14 r15 (hf3.frWord hZ.regs.w16 (by decide) (by decide)) (hf3.frWord hZ.regs.w96 (by decide) (by decide)) hpc3 hr3
    (keep := own) (fun b hb ↦ ⟨List.mem_cons_of_mem _ hb, fun he ↦ hnew (he ▸ hb)⟩) (ProverAsm.Whir.Open.own_nodup hk) fun st4 σ4 hk4 hf4 ho4 hg4 e0 e1 e2 hpc4 hr4 ↦ ?_
  · unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (ProverAsm.Whir.Open.own_live hM3.kept hb).1 _ (show 128 * i + j < 128 * T by omega)
  rw [v2] at e0 e1 e2
  have hsame : OwnSame own st.data.dmem st4.data.dmem := hM3.same.trans fun b hb ↦ ho4 b (List.mem_cons_of_mem _ hb)
  have hfr := hM3.frame.trans hf4
  refine value_send hE hI htb hp hobs hsend hSo (by omega) hk4 hpc4 hr4 e0 e1 e2 hg4.r15 (hfr.frWord w7824 (by decide) (by decide))
    (Eqs.proverState (fun i hi ↦ (ho4 _ List.mem_cons_self _ (inRange_lt' hi)).trans (hM3.state _ (inRange_lt' hi))) hsame hbl hps) hbl hnd hg stop fun st5 σ5 v hk5 hf5 ho5 hpc5 c1 c2 c3 c4 c5 c6 c7 c8 c9 hr5 ↦ ?_
  exact cont st5 σ5 l3 v hk5 (hfr.trans hf5) ((hsame.sub fun b hb ↦ (mem_without.mp hb).1).trans ho5) hpc5 c1 c2 c3 c4 c5 (c6.trans hg4.r12) (c7.trans hg4.rbx) c8 c9 hr5

end

#guard_axioms value_all

end

end ProverAsm.Whir.Rec.Commit
