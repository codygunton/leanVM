module

public import ProverAsm.Whir.Rec.Grind.Piece
public import ProverAsm.Whir.Rec.Grind.Cuts
public import ProverAsm.Transcript.X64Tier.CalleesStop
import ProverAsm.Heavy

/-!
# The call of `grind` in a level that is not the last (3209 to 3210)

`edge_grind`: from the cut 3209 each run comes to `grind`'s return, with the nonce bound and sent, or with the transcript as it was where the search finds none, or it ends at a refused allocation
inside `grind`.
-/

namespace ProverAsm.Whir.Rec.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.TranscriptTier (grindStack grindSym grindFound)
open ProverAsm.Transcript.X64Tier.Callees (GrindAllocOffSpec)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Transcript (Holds)
open ProverAsm.Model.Whir.Recursive (LevelState)

public section

theorem oneG : OneRegion cG recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩

theorem keeps {S : SState} {rs : List Reg64} (h : keepsRegs S rs = true) {r : Reg64} (hr : r ∈ rs) : S.reg r = some (.reg r) := by simpa using List.all_eq_true.mp h r hr

theorem grind_mem : grindSym ∈ recCallees := callee_of_site 3209 (by decide +kernel) (by decide +kernel)

variable [Host] {rt : Runtime} {S Sg : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData}
  {own : List (BitVec 64 × Nat)} {k i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {s0 st : MachineState} {R : MachineState → Prop}

/-- **From the cut 3209 to `grind`'s return.** -/
theorem edge_grind (hp : Placed recCode k) (hG : GrindAllocOffSpec rt Sg tb cell sc.off) (hn : grindStack Sg + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h1 : 1 ≤ level.logInvRate) (h2 : 1 ≤ next.logInvRate)
    (hlen : s.ps.proof.length < 2 ^ 61) (hg0 : s.ps.fs.ground = none) (h : AtGrind rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z st.data) (hpc : st.pc = Host.addrOf (k + 3209))
    (hr : Reaches s0 st)
    (cont : ∀ st' σ1 own1 sp, Holds s.ps.fs sp → st'.pc = Host.addrOf (k + 3210) → (reg st'.data .r14).toNat = eWord (oodSent s z) 0 → Reaches s0 st' →
      ((grindFound sp = none ∧ (reg st'.data .rax).setWidth 8 = 1 ∧ Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ1 own1 [] sp s.ps.proof st'.data) ∨
        ∃ x, grindFound sp = some x ∧ (reg st'.data .rax).setWidth 8 = 0 ∧
          Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ1 own1 [] (Id.run (absorbNonce (m := Id) keccakF1600 sp x)).2 (s.ps.proof ++ x.toBytes) st'.data) →
      Eventually (step1 Host.exe) R st')
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS8 : recFrame + 8 ≤ S := by omega
  obtain ⟨sp, hsp, B⟩ := SpBase.of_base h.base
  have hP : Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ' own [] sp s.ps.proof st.data :=
    ⟨by rw [List.append_nil]; exact B, ⟨h.opened, h.sizes, h.eq, h.fresh, h.freshRows, h.value1, h.index⟩, h.value2, h.one, h.rbx, h.r15⟩
  obtain ⟨lines, hk0⟩ := B.kept
  obtain ⟨pb, hps, hbl, hnd, hA⟩ := B.transcript
  have hnb : (pb.blocks.map (·.1)).Nodup := (List.nodup_append.mp hnd).2.1
  let g := ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  refine frame_walk H hAr hk0 hS8 hp wG oneG hg hpc (fun p hp' ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hp'
    refine hk0.rsp.trans ((ptr_slot oneG hg 0).trans ?_).symm
    simp [slot]
  obtain ⟨o1, o2, o3, o4⟩ := wG_ok
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hk0 (by omega) hS8 oneG hg hl1 o2 (by omega) o1 (by decide)
  obtain ⟨hs1, hps1⟩ := off_step H hk0 hx1 hbl hps
  have hdi : reg st1.data .rdi = a.ps := (leaf_reg hl1 o3).trans h.rdi
  have hH := heap_of H hk1 hps1 hbl hnb
  obtain ⟨c1, c2, c3⟩ := caps_lt hps1
  have hB := blocks_heapOf c1 c2 c3
  refine call_step (abort_if (hG σ' T pool wp { sc with lines := lines } sp s.ps.proof s.ps.openings (heapOf pb) htb rfl) hlen) hl1.2.2.1
    (grindPre hE hI htb hk1 (by omega) hn (by decide) hH (fun b hb ↦ hbl b (hB ▸ hb)) (hsp.ground.symm.trans hg0) hdi) hr1 (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_)
    fun st' h1 h2 ↦ stop _ (rec_sub grind_mem hr1 hl1.2.2.1 h1 h2)
  obtain ⟨hq2, hoff⟩ := hq2
  rw [hl1.2.2.2] at hpc2
  obtain ⟨σ2, lines2, v, hk2, hf2, hs2, hsv, hvb, hres⟩ := grind_back (F := recFrame) H hAr hk1 (by omega) hn hps1 hbl hdi hq2 (hdi ▸ hoff) (rsp_back hk1.rsp hsp2)
  obtain ⟨n1, n2, n3, n4⟩ := names_swap hps1 hbl hnd hA hk2.own hk2.la hvb
  have hreg : ∀ r ∈ [Reg64.r13, .r12, .rbx, .r15, .r14], reg st2.data r = reg st.data r := fun r hr ↦ by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (hsv r hc).trans (leaf_reg hl1 (keeps o4 hr))
  have hstep : ∀ sp' pf', ProverAsm.Statement.Whir.ProverStateAt st2.data.dmem a.ps sp' pf' s.ps.openings (withProof pb v) →
      Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ2 (without own ((hdrOf pb.proof).block 1) ++ v.block 1) [] sp' pf' st2.data := fun sp' pf' hst ↦
    hP.step hE h1 h2 ⟨lines2, hk2⟩ (hf1.trans hf2) (by decide) ((hs1.sub fun b hb ↦ (mem_without.mp hb).1).trans hs2) (fun b hb ↦ List.mem_append_left _ hb) n3
      (by rw [List.append_nil]; exact ⟨_, hst, n4, n1, fun q hq ↦ let ⟨n, h⟩ := n2 q hq; ⟨n, List.mem_append_left _ h⟩⟩)
      fun r hr ↦ hreg r (List.mem_append_left [Reg64.r14] hr)
  refine cont st2 σ2 (without own ((hdrOf pb.proof).block 1) ++ v.block 1) sp hsp hpc2 (by rw [hreg .r14 (by simp)]; exact h.value0) hr2 ?_
  rcases hres with ⟨h1, h2, h3⟩ | ⟨x, h1, h2, h3⟩
  · exact .inl ⟨h1, h2, hstep _ _ h3⟩
  · exact .inr ⟨x, h1, h2, hstep _ _ h3⟩

end

end ProverAsm.Whir.Rec.Grind
