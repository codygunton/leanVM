module

public import ProverAsm.Whir.Rec.Grind.Piece
public import ProverAsm.Whir.Rec.Grind.Cuts
public import ProverAsm.Whir.Rec.Kit.Walk2
public import ProverAsm.Whir.Rec.Kit.PowersCall
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# The powers of `λ` in a level that is not the last (3238 to 3244)

`edge_powers`: from `duplex`'s return each run comes to the return of `powers`, with one power for each query, or ends at a refused allocation inside it.
-/

namespace ProverAsm.Whir.Rec.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.Whir (VecUsizesAt)
open ProverAsm.Contract.Bus.TableInputs (PowersSpec powersLabel)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)

public section

theorem oneP : OneRegion cP recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩

theorem powers_mem : powersLabel ∈ recCallees := callee_of_site 3243 (by decide +kernel) (by decide +kernel)

theorem keepsP {S : SState} {rs : List Reg64} (h : keepsRegs S rs = true) {r : Reg64} (hr : r ∈ rs) : S.reg r = some (.reg r) := by simpa using List.all_eq_true.mp h r hr

variable [Host] {rt : Runtime} {S N : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData}
  {own : List (BitVec 64 × Nat)} {k i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {sp : Sponge} {pf : List UInt8} {ptr v0 : BitVec 64} {qs : List Nat} {lam : E}
  {s0 st : MachineState} {R : MachineState → Prop}

/-- **From `duplex`'s return to that of `powers`.** -/
theorem edge_powers (hp : Placed recCode k) (hPo : PowersSpec rt N) (hn : N + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0)
    (htb : sc.tbs 0 = tb) (h1 : 1 ≤ level.logInvRate) (h2 : 1 ≤ next.logInvRate) (h : Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ' own [ptr] sp pf st.data)
    (hq0 : 0 < qs.length) (hq : qs.length < 2 ^ 58) (hvq : VecUsizesAt st.data.dmem (fr m0 1856) ptr qs) (hhq : Held own ptr (8 * qs.length)) (hlam : EAt st.data.dmem (fr m0 2656) lam)
    (hr14 : reg st.data .r14 = fr m0 2656) (h2568 : WordAt st.data.dmem (fr m0 2568) 8 v0.toNat) (hpc : st.pc = Host.addrOf (k + 3238)) (hr : Reaches s0 st)
    (cont : ∀ st' σ1 own1 pp, st'.pc = Host.addrOf (k + 3244) → (reg st'.data .rbp).toNat = qs.length → WordAt st'.data.dmem (fr m0 2568) 8 v0.toNat → EAt st'.data.dmem (fr m0 2656) lam →
      Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ1 own1 [ptr, pp] sp pf st'.data → VecUsizesAt st'.data.dmem (fr m0 1856) ptr qs → Held own1 ptr (8 * qs.length) →
      ProverAsm.Statement.Bus.VecEAt st'.data.dmem (fr m0 2152) pp (powers lam qs.length) → Held own1 pp (24 * qs.length) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨lines, hk0⟩ := h.base.kept
  obtain ⟨pb, hps, hbl, hnd, hA⟩ := h.base.transcript
  let g := ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 qs.length]
  have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  have hnat : (BitVec.ofNat 64 qs.length).toNat = qs.length := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine frame_walk H hAr hk0 hS hp wP oneP hg hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨rfl, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [cP, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · refine hk0.rsp.trans ((ptr_slot oneP hg 0).trans ?_).symm
      simp [slot]
    · exact hr14.trans (ptr_slot oneP hg 2656).symm
  · obtain rfl := List.mem_singleton.mp hw
    obtain ⟨_, -, -, h16, -⟩ := hvq.1
    rw [← fr_off] at h16
    show WordAt st.data.dmem (fr m0 1872) 8 (BitVec.ofNat 64 qs.length).toNat
    rw [hnat]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt h16
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := wP_ok
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hk0 (by omega) hS oneP hg hl1 o2 (by omega) o1 (by decide)
  obtain ⟨hs1, hps1⟩ := off_step H hk0 hx1 hbl hps
  have hdi : reg st1.data .rdi = slot m0 recFrame 2152 := (leaf_reg hl1 o3).trans (ptr_slot oneP hg 2152)
  have hsi : reg st1.data .rsi = slot m0 recFrame 2656 := (leaf_reg hl1 o4).trans (ptr_slot oneP hg 2656)
  have hdx : (reg st1.data .rdx).toNat = qs.length := (congrArg BitVec.toNat (leaf_reg hl1 o5)).trans hnat
  have hlam1 : EAt st1.data.dmem (fr m0 2656) lam := (hf1.fr (o := 2656) (n := 24) (by decide) (by decide)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes lam)) hlam
  refine call_step (abort_in (hPo σ' lam qs.length)) hl1.2.2.1 (powers_pre hE hI htb hk1 (by omega) (by decide) hn (by omega) (by omega) (by omega) hdi hsi hdx hq hlam1) hr1
    (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_) fun st' h1 h2 ↦ stop _ (rec_sub powers_mem hr1 hl1.2.2.1 h1 h2)
  rw [hl1.2.2.2] at hpc2
  obtain ⟨σ2, pp, hk2, hf2, hs2, hsv, hpse, hv⟩ := powers_back (f' := recFrame) H hAr hk1 (by omega) hn (by omega) hdi hq0 hq2 (rsp_back hk1.rsp hsp2)
  obtain ⟨n1, n2⟩ := names_add hnd hA hbl hk2.own hk2.la
  have hreg : ∀ r ∈ [Reg64.r13, .r12, .rbx, .r15], reg st2.data r = reg st.data r := fun r hr ↦ by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> rfl
    exact (hsv r hc).trans (leaf_reg hl1 (keepsP o7 hr))
  have hs := hs1.trans hs2
  have hf := hf1.trans hf2
  have hps2 := Eqs.proverState hpse hs2 hbl hps1
  exact cont st2 σ2 _ pp hpc2 (by rw [hsv .rbp rfl, leaf_reg hl1 o6]; exact hnat) (hf.word (by decide) (by decide) h2568) ((hf2.fr (o := 2656) (n := 24) (by decide) (by decide)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes lam)) hlam1)
    (h.step hE h1 h2 ⟨lines, hk2⟩ hf (by decide) hs (fun b hb ↦ List.mem_cons_of_mem _ hb) (fun _ h _ ↦ h) ⟨pb, hps2, fun b hb ↦ List.mem_cons_of_mem _ (hbl b hb), n1, n2⟩ hreg)
    ⟨(hf.fr (o := 1856) (n := 24) (by decide) (by decide)).vec hvq.1, (Eqs.ofOwn hs hhq).usizes hvq.2⟩ (hhq.mono fun b hb _ _ ↦ List.mem_cons_of_mem _ hb) hv
    (.inr ⟨(pp, 24 * qs.length), List.mem_cons_self, rfl, Nat.le_refl _⟩) hr2

end

end ProverAsm.Whir.Rec.Grind
