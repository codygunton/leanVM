module

public import ProverX64V3Clmul.Shim.ProgramNew.Iv.StepB
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Iv.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Program::new`'s IV phase: `keccak_hash`

At `mc`, `keccak_hash(456(%rsp), block, 9 + 128 n)`: the IV's 32 bytes into the frame, read back
as the words `60` to `63` at `kh` (`mc_kh`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Iv

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wMc := run ProverX64V3Clmul.Isa.ProgramNew.code [] ivCuts mc.i mc.S

/-- The IV's words, as `keccak_hash` returns them. -/
def ivM : List (Nat × Nat × Nat) := [(0, 464, 60), (0, 472, 61), (0, 480, 62), (0, 488, 63)]

theorem digestBytes_length (h : LeanVM.Protocol.Digest256) :
    (LeanVM.Protocol.KeccakHash.digestBytes h).length = 32 := by
  simp [LeanVM.Protocol.KeccakHash.digestBytes, LeanVM.Protocol.KeccakHash.wordBytes]

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData}

/-- A frame byte's address. -/
theorem frame_toNat' (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S) {o : Nat}
    (ho : o < fsz + 8) :
    (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - fsz + o := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]

/-- **A frame byte**: on the call's stack, not handed out. -/
theorem frame_byte (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S) {o : Nat}
    (ho : o < fsz + 8) :
    scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) ∧
      ¬Fresh σ0 m0 (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) := by
  have hx := frame_toNat' hpre hS ho
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hm, hown, -⟩ := frame_ok hpre hS (a := rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o)
    (by rw [hx]; omega) (by rw [hx]; omega)
  refine ⟨frame_stack hpre hS (by rw [hx]; omega) (by rw [hx]; omega), fun h => h.elim hown fun h => ?_⟩
  unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

end

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- **`mc`'s step**: `keccak_hash` of the block, the IV's words at `kh`. -/
theorem mc_kh (hp : Placed ProverX64V3Clmul.Isa.ProgramNew.code r.k) (hkh : KeccakHashSpec rt Sc)
    (hS : Sc + fsz ≤ S) (hr : r.Ok rt S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S mc (PMc rt r) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S kh (PKh rt r) g' st') st := by
  have hpre := hr.2
  have hfsz : fsz = 544 := rfl
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨⟨hG, h74, h73, ⟨hdf0, σ1, hB⟩⟩, hbs⟩ := hA.p
  have hn57 := hG.2.2.1
  have hib : ib r g ∈ σ1.live := (hB.2.2.2.2.1.2 _ (by simp)).2.1
  have hsb : sb r g ∈ σ1.live := (hB.2.2.2.2.1.2 _ (by simp)).2.1
  have hibF : ∀ i < 9 + 128 * r.prog.length, Fresh r.σ0 r.m0 (g 73 + BitVec.ofNat 64 i) :=
    (hB.2.2.2.2.1.2 _ (show ib r g ∈ [sb r g, ib r g] by simp)).2.2
  have hnf := hB.2.2.2.2.2.1
  refine At2.walk hp hA (cuts := ivCuts) (jt := []) wMc ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel r.σ0.own) r.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp := rsp_call hA (by decide) hm (by decide +kernel)
  have hso1 := leaf_stack hpre (by omega) hA (by decide) hm (by decide +kernel)
  have hB1 : RtB True rt r.σ0 r.m0 [sb r g, ib r g] σ1 st1.data :=
    RtB.write hpre hB hso1 hk1 (ws := []) (fun _ h => .inl h) (by simp)
  have hG1 : IvG r g st1.data := hG.frame (live_kept_write hpre hnf hsb hso1 fun _ h => h)
  have hbs1 : BytesAt st1.data.dmem (g 73) (ivIn r.prog) := fun i hi => by
    rw [live_kept_write hpre hnf hib hso1 (fun _ h => h) i (by rw [ivIn_length] at hi; exact hi)]
    exact hbs i hi
  obtain ⟨hmapI, hnwI, -, -, -, -⟩ := hB1.1.2.1.1.2.2 _ hib
  dsimp only [ib] at hmapI hnwI
  have h17 : g 17 = rspOf r.m0 - BitVec.ofNat 64 fsz := base17 hA
  have hout : reg st1.data .rdi = rspOf r.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 464 :=
    (hm.regs .rdi (.ptr 0 464) rfl).trans ((eval_ptr (region0 (by decide)) 464).trans (by rw [h17]))
  have hrsi : reg st1.data .rsi = g 73 := hm.regs .rsi (.var 73) rfl
  have hrdx : (reg st1.data .rdx).toNat = (ivIn r.prog).length := by
    rw [show reg st1.data .rdx = g 74 from hm.regs .rdx (.var 74) rfl, ivIn_length, h74, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hframe : ∀ i < 32, scratchRet r.m0 S (rspOf r.m0 - BitVec.ofNat 64 fsz +
      BitVec.ofNat 64 464 + BitVec.ofNat 64 i) ∧ ¬Fresh r.σ0 r.m0 (rspOf r.m0 -
      BitVec.ofNat 64 fsz + BitVec.ofNat 64 464 + BitVec.ofNat 64 i) := fun i hi => by
    rw [ProverAsm.Model.End.Repr.addr_add]; exact frame_byte hpre (by omega) (by omega)
  have hx464 := frame_toNat' hpre (by omega) (o := 464) (by omega)
  have hnwO : NoWrap (rspOf r.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 464) 32 := by
    unfold NoWrap; rw [hx464]; omega
  have hrt1 := rtPre_call hpre hS hB1.1 hk0 hrsp
  have hPc : KeccakHashPre rt Sc σ1 (ivIn r.prog) st1.data := by
    refine ⟨hrt1, (by call_rule hm.df.trans hdf0), hrdx, by rw [hrsi]; exact hbs1, fun q hq => ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> dsimp only
      · rw [hout]
        refine ⟨fun i hi => hk0.getRt (fun ho => (hframe i hi).2 (.inl ho)) ?_, hnwO, fun i hi => ⟨fun ho => (hframe i hi).2 (hB1.1.2.2 _ ho),
          fun hs => ?_⟩⟩
        · rw [ProverAsm.Model.End.Repr.addr_add]
          exact (frame_ok hpre (by omega) (by rw [frame_toNat' hpre (by omega) (by omega)]; omega)
            (by rw [frame_toNat' hpre (by omega) (by omega)]; omega)).1
        · -- the callee's stack is below the frame's base
          have h1 : (rspOf st1.data).toNat = (rspOf r.m0).toNat - fsz := by
            rw [hrsp, toNat_sub_ofNat (by omega)]
          unfold scratchRet at hs
          rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega),
            toNat_add_ofNat _ _ (by omega), hx464] at hs
          omega
      · rw [hrsi, ivIn_length]
        refine ⟨hmapI, hnwI, fun i hi => ⟨hB1.1.2.1.1.1 _ hib i hi, fun hs =>
          live_off_stack hpre hnf hib hi (scratch_call hpre hS hrsp hs)⟩⟩
    · rw [hout, hrsi, ivIn_length]
      exact apart_of_bytes (by decide) (by omega) fun i hi j hj he =>
        (hframe i hi).2 (by rw [he]; exact hibF j hj)
    · rw [hout]
      intro l hl i hi hp
      obtain ⟨j, hj, he⟩ := inRange_cases hnwO hp
      exact hpre.1.2.2.2.2.2 l hl i hi (by rw [he]; exact (hframe j hj).1)
    · rw [hout, hrsi, ivIn_length]
      refine consts_call hpre hS hB1.1 hrsp (fun a ha ht => ?_) fun a ⟨q, hq, hin⟩ => ?_
      · rw [hso1 _ ha.2.2]
        refine mine_kept hpre (by omega) hA (by decide) ha ?_
        have h23 : g 23 = tablesRegion.1 :=
          base_ghost hA (r := 8) (l := gPowTablesLabel) rfl (by decide +kernel)
        rw [h23]
        exact ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · obtain ⟨i, hi, rfl⟩ := inRange_cases hnwO hin
          exact .inl (hframe i hi).1
        · obtain ⟨i, hi, rfl⟩ := inRange_cases hnwI hin
          exact .inr (hibF i hi)
  refine Eventually.mono (At2.call (B := kh) (P' := PKh rt r) (H' := Hp r.σ0 r.m0) hA hm hpc
    (hkh σ1 (ivIn r.prog)) hPc rfl (σ := []) (res := []) (resM := ivM) (p := 11)
    (lim := [(0, 0, 8)])
    (clim := [(0, 464, 496)]) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sc a ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  rintro st2 ⟨σ2, hdf2, ⟨hpost, hown2⟩, hkl2, hsub2, hdig, hhq⟩
  rw [hout] at hpost hdig
  have hG2 : ∀ a, InRange (rspOf r.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 464) 32 a →
      scratchRet r.m0 S a := fun a h => by
    obtain ⟨i, hi, rfl⟩ := inRange_cases hnwO h
    exact (hframe i hi).1
  have hB2 := RtB.same hpre hS hB1 hk0 hrsp hpost hG2 hown2 (fun b => ⟨hsub2 b, hkl2 b⟩) hhq
  have hsbk := live_kept_post hpre hS hB1.1 hB1.2.2.2.2.2.1 hrsp hpost hsb fun i hi h =>
    live_off_stack hpre hnf hsb hi (hG2 _ h)
  refine ⟨rt_callEffIn hpre hS hA (by decide) (by decide) hm hrsp hB1.1 hpost (fun a h => ?_),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] ivM) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_cases hnwO h
    refine ⟨(0, 464, 496), List.mem_singleton_self _, _, _, region0 (by decide), ?_, ?_⟩ <;>
      rw [h17, toNat_add_ofNat _ _ (by rw [hx464]; omega), hx464, toNat_sub_ofNat (by omega)] <;>
      simp only <;> omega
  · refine ⟨(hG1.frame hsbk).ghosts (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩), h73, ⟨hdf2, σ2, hB2⟩, fun j hj => ?_⟩
    have hw := word_bsWord hdig (o := 8 * j) (by rw [digestBytes_length]; omega)
    have hiv : LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.KeccakHash.keccak256
        (ivIn r.prog)) = ivBytes r.prog := (ivBytes_eq r.prog).symm
    rw [ProverAsm.Model.End.Repr.addr_add, hiv] at hw
    have e : ∀ j < 4, gC [] [] ivM (mc.envAt r.k g st.data) st2.data (60 + j) =
        word st2.data.dmem ((mc.envAt r.k g st.data).base 0 + BitVec.ofNat 64 (464 + 8 * j)) := by
      intro j hj
      interval_cases j <;> rfl
    rw [e j hj, Env.base_eq (region0 (by decide)), h17]
    exact hw

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Iv
