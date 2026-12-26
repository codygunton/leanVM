module

public import ProverAsm.Runtime.X64.OfContractsRest
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Count

/-!
# `walk::<Segment>::{closure#17}` (x86-64) meets its contract

The two returns (`ret_stage`), then the stages composed: `readK_spec`, `ReadKSpec` with 96 bytes of
stack above the callees', from the contracts of `Segment::over` and of
`RawVec<(u8, u32)>::grow_one`. **`readK_of_contracts`**: from `over`'s and the runtime's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ReadK

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec (GrowOneSpecFor)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.Links (OkAt walk_exp allOf_mono' word_of_write t32 eval_t32
  toNat_ofNat_toNat)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverX64V3Clmul.Pool.Fixups (load_eval)
open ProverX64V3Clmul.Execute.SegWalk.HeapBase (inK_ok inK_err)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (slot_ensure afterOver_over cntOver_nbump
  readOver_eq cntOver)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (inK)
open ProverAsm.Model.Segments (SegMem)

public section

variable [Host] {k : Nat} {c : RCtx} {x : UInt32} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr}

/-- **A return**: the result's words `mem` written, the saved registers popped, back at the return
address: `SegCallPost` of the body's machine, with what holds of the returned state. -/
theorem ret_stage (hp : Placed SegmentClosure17.code k) (P : c.Pre) {i : Nat} {mem : List Write}
    (hw : Walk i (atS [] 72 .rbx) (retE mem))
    (hmem : AllOf (fun w : Write ↦ w.r = 2 ∧ w.off + w.n ≤ 72) mem) (st : MachineState)
    (B : RB c σ1 h1 s1 tb1 st.data.dmem) (R : Rg c x st.data) (hpc : st.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf c.m0 ∧
      rspOf st'.data = rspOf c.m0 + 8#64 ∧
        (∃ S, Match (renv c.F c.sa st.data [(c.out, 72)] []) S st'.data ∧ S.mem = mem) ∧
        ∀ ret : MachineData → Prop, ret st'.data →
          SegCallPost c.rt (c.S + 96) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb s1
            (InRange c.out faultBytes) (fun _ ↦ ret) c.m0 st'.data) st := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  have hO : Off c.F c.sa st.data.dmem c.out 72 := B.outOff P
  let env := renv c.F c.sa st.data [(c.out, 72)] []
  have hwf : env.WFRo := B.wf1 P hO
  refine walk_exp hp hw hwf ⟨trivial, trivial⟩ hpc (R.matchAt R.rbx) ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_,
    trivial⟩
  have O := OkAt.of hm1 hS
  have hout : SameOutside st.data.dmem st1.data.dmem (InRange c.out faultBytes) :=
    leaf_outside hwf hm1 O.mem (allOf_mono' (fun w ⟨h1, h2⟩ ↦ ⟨c.out, 72, by rw [h1]; rfl,
      fun p hp' ↦ ProverX64V3Clmul.Execute.SegWalk.inRange_of_off (n := 72) hO.2.1 h2 hp'⟩) hmem)
  have pop : ∀ y ∈ RCtx.saved, (y.2, Sym.load 0 y.1 8) ∈ [(Reg64.rbx, Sym.load 0 48 8),
      (.r12, .load 0 56 8), (.r13, .load 0 64 8), (.r14, .load 0 72 8), (.r15, .load 0 80 8),
      (.rbp, .load 0 88 8)] → reg st1.data y.2 = reg c.m0 y.2 := fun y hy hmem ↦ by
    refine (O.rv _ hmem).trans ?_
    refine (load_eval (v := (reg c.m0 y.2).toNat) ?_).trans (toNat_ofNat_toNat _)
    rw [renv_base0]; exact B.saves y hy
  have hsv : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = c.m0.regs.get64 r := by
    intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact pop (48, .rbx) (by simp [RCtx.saved]) (by simp)
    · exact pop (88, .rbp) (by simp [RCtx.saved]) (by simp)
    · exact pop (56, .r12) (by simp [RCtx.saved]) (by simp)
    · exact pop (64, .r13) (by simp [RCtx.saved]) (by simp)
    · exact pop (72, .r14) (by simp [RCtx.saved]) (by simp)
    · exact pop (80, .r15) (by simp [RCtx.saved]) (by simp)
  refine .done _ ⟨?_, ?_, ⟨S, hm1, O.mem⟩, fun _ hret ↦
    B.finish P (hm1.kept_ro hwf) hout hsv (hm1.df.trans R.df) fun _ ↦ hret⟩
  · -- The return address is the entry's.
    rw [show st1.pc = Int64.ofBitVec ((Sym.load 0 96 8).eval env) from hpc1]
    have hget : ∀ j < 8, c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) =
        some ((c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj ↦ by
      have : (c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j)).isSome := by
        refine mapped_byte P.on.rt.1.2.2 (P.stack_iff.2 ?_)
        rw [show (rspOf c.m0 + BitVec.ofNat 64 j).toNat = c.R.toNat + j from
          toNat_add_of_lt (by change c.R.toNat + j < _; omega)]
        omega
      revert this
      cases c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) <;> simp
    rw [retOf, loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
    show Int64.ofBitVec (env.load 0 96 8) = _
    unfold Env.load
    congr 3
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    have e : env.base 0 + BitVec.ofNat 64 (96 + j) = c.R + BitVec.ofNat 64 j := by
      rw [renv_base0, BitVec.ofNat_add, ← BitVec.add_assoc, ← c.R_eq]
    show (st.data.dmem.get? _).getD 0 = _
    rw [e, B.retA j hj]
  · rw [O.rsp, renv_base0]
    show _ = c.R + 8#64
    rw [c.R_eq, show BitVec.ofInt 64 104 = 96#64 + 8#64 from by decide, BitVec.add_assoc]

/-- **The returns**, `Ok` for a word in `K`, else the fault: `ReadKSpec`'s post. -/
theorem rets_stage (hp : Placed SegmentClosure17.code k) (P : c.Pre) (st : MachineState)
    (A : AtRet c k x st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf c.m0 ∧
      rspOf st'.data = rspOf c.m0 + 8#64 ∧
        let r := c.s.read x.toNat
        SegCallPost c.rt (c.S + 96) c.σ (reg c.m0 .rsi) c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb r.2.2
          (InRange (reg c.m0 .rdi) faultBytes)
          (fun _ m' ↦ match inK r.1 with
            | .ok k => WordAt m'.dmem (reg c.m0 .rdi) 4 (2 ^ 32 - 1) ∧
                WordAt m'.dmem (reg c.m0 .rdi + 8#64) 8 k.lane.toNat ∧
                WordAt m'.dmem (reg c.m0 .rdi + 16#64) 4 r.2.1
            | .error _ => WordAt m'.dmem (reg c.m0 .rdi) 4 2) c.m0 st'.data) st := by
  obtain ⟨σ2, h2, tb2, B, R, h8, h13, hpc⟩ := A
  generalize c.s.read x.toNat = r at B h8 h13 hpc ⊢
  dsimp only
  have hr2 : (renv c.F c.sa st.data [(c.out, 72)] []).regions[2]? = some (c.out, 72) := rfl
  have z : c.out + BitVec.ofNat 64 0 = c.out := BitVec.add_zero _
  by_cases hK : r.1.c1 = 0 ∧ r.1.c2 = 0
  · rw [ite_eq_left hK] at hpc
    rw [inK_ok hK]
    dsimp only
    refine (ret_stage hp P okr_walk (by simp [okW, AllOf]) st B R hpc).mono
      fun st' ⟨e1, e2, ⟨S', hm', hmem⟩, e3⟩ ↦ ⟨e1, e2, e3 _ ⟨?_, ?_, ?_⟩⟩
    · have := word_of_write hm' hr2 (o := 0) (n := 4) (by decide) (v := .lit 4294967295)
        (x := 4294967295) (fun j hj ↦ by rw [hmem]; exact findWrite_head hj)
        (BitVec.toNat_ofNat _ _) (by decide)
      rw [z] at this; exact this
    · exact word_of_write hm' hr2 (o := 8) (n := 8) (by decide) (v := .reg .r8)
        (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl) (congrArg BitVec.toNat h8)
        (BitVec.isLt _)
    · have hlt : r.2.1 < 2 ^ 32 := by rw [← h13]; exact Nat.mod_lt _ (by decide)
      refine word_of_write hm' hr2 (o := 16) (n := 4) (by decide) (v := t32 .r13)
        (fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl) ?_ (lt_of_lt_of_eq hlt (by norm_num))
      exact (ProverX64V3Clmul.Execute.Links.trunc32_toNat _).trans h13
  · rw [ite_eq_right hK] at hpc
    rw [inK_err hK]
    dsimp only
    refine (ret_stage hp P err_walk (by simp [errW, AllOf]) st B R hpc).mono
      fun st' ⟨e1, e2, ⟨S', hm', hmem⟩, e3⟩ ↦ ⟨e1, e2, e3 _ ?_⟩
    have := word_of_write hm' hr2 (o := 0) (n := 4) (by decide) (v := .lit 2) (x := 2)
      (fun j hj ↦ by rw [hmem]; exact findWrite_head hj)
        (BitVec.toNat_ofNat _ _) (by decide)
    rw [z] at this; exact this

/-- **The stages up to the returns.** -/
theorem body_stage (hp : Placed SegmentClosure17.code k) (P : c.Pre) (hO : OverSpec c.rt c.S)
    (hgo : GrowOneSpecFor Arith.Reads.RC.pendGrowLabel 8 4 c.rt c.S)
    (hx : x.toNat = u32Arg c.m0 .r8) :
    Eventually (step1 Host.exe) (fun st' ↦ AtRet c k x st' ∨ AtStop st')
      ⟨c.m0, Host.addrOf (k + 0)⟩ := by
  have stop : ∀ {R' : MachineState → Prop} st, AtStop st →
      Eventually (step1 Host.exe) (fun st' ↦ R' st' ∨ AtStop st') st := fun st h ↦ .done _ (.inr h)
  refine (entry_stage hp P hx).bind fun st1 A1 ↦ ?_
  refine (slot_stage hp P hO st1 A1).bind fun st2 h2 ↦ ?_
  rcases h2 with A2 | h2
  swap
  · exact stop st2 h2
  refine (cell_stage hp P st2 A2).bind fun st3 A3 ↦ ?_
  cases ho : c.s.own x.toNat
  · -- A cell of the overlay.
    have ho' : (c.s.ensure x.toNat).own x.toNat = false := ho
    have hsl : (c.s.ensure x.toNat).slot x.toNat = (c.s.ensure x.toNat).over x.toNat := by
      simp [SegMem.slot, ho']
    rw [hsl, show (if c.s.own x.toNat = true then 70 else 97) = 97 from
      ite_eq_right (by rw [show c.s.own x.toNat = false from ho]; decide)] at A3
    have hcnt : ((c.s.ensure x.toNat).over x.toNat).1.count + 1 < 2 ^ 32 := by
      have := P.2.2.2
      rw [← hx, ← slot_ensure c.s x.toNat, hsl] at this
      exact this
    have hnb := cntOver_nbump c.s x.toNat
    have hnbP : c.s.seg.nbump + 1 < 2 ^ 8 := P.2.2.1
    have psh : ∀ st4, AtP c k 112 x (cntOver (afterOver c.s x.toNat) x.toNat)
        ((c.s.ensure x.toNat).over x.toNat).1 st4 →
        Eventually (step1 Host.exe) (fun st' ↦ AtRet c k x st' ∨ AtStop st') st4 := fun st4 A4 ↦
      (push_stage hp P (by rw [hnb]; exact hnbP) hcnt
        ((read_not_own ho).trans (by rw [readOver_eq])) st4 A4).mono fun _ ↦ .inl
    refine (over2_stage hp P hO ho (T := afterOver c.s x.toNat) (afterOver_over c.s x.toNat) hcnt st3
      A3).bind fun st4 h4 ↦ ?_
    rcases h4 with A4 | A4 | h4
    · refine (grow_stage hp P hgo (by rw [hnb]; omega) st4 A4).bind fun st5 h5 ↦ ?_
      rcases h5 with A5 | h5
      · exact psh st5 A5
      · exact stop st5 h5
    · exact psh st4 A4
    · exact stop st4 h4
  · -- An own cell.
    have ho' : (c.s.ensure x.toNat).own x.toNat = true := ho
    have hsl : (c.s.ensure x.toNat).slot x.toNat = (c.s.mem.cells x.toNat, c.s.ensure x.toNat) := by
      simp [SegMem.slot, ho']; rfl
    rw [hsl, show (if c.s.own x.toNat = true then 70 else 97) = 70 from ite_eq_left ho] at A3
    exact own_stage hp P hx ho st3 A3

/-- **The whole call** `c`. -/
theorem call_stage (hp : Placed SegmentClosure17.code k) (P : c.Pre) (hO : OverSpec c.rt c.S)
    (hgo : GrowOneSpecFor Arith.Reads.RC.pendGrowLabel 8 4 c.rt c.S) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf c.m0 ∧
      rspOf st'.data = rspOf c.m0 + 8#64 ∧
        let r := c.s.read (u32Arg c.m0 .r8)
        SegCallPost c.rt (c.S + 96) c.σ (reg c.m0 .rsi) c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb r.2.2
          (InRange (reg c.m0 .rdi) faultBytes)
          (fun _ m' ↦ match inK r.1 with
            | .ok k => WordAt m'.dmem (reg c.m0 .rdi) 4 (2 ^ 32 - 1) ∧
                WordAt m'.dmem (reg c.m0 .rdi + 8#64) 8 k.lane.toNat ∧
                WordAt m'.dmem (reg c.m0 .rdi + 16#64) 4 r.2.1
            | .error _ => WordAt m'.dmem (reg c.m0 .rdi) 4 2) c.m0 st'.data) ∨ AtStop st')
      ⟨c.m0, Host.addrOf (k + 0)⟩ := by
  obtain ⟨x, hx⟩ : ∃ x : UInt32, x.toNat = u32Arg c.m0 .r8 :=
    ⟨UInt32.ofBitVec ((reg c.m0 .r8).setWidth 32), rfl⟩
  rw [← hx]
  refine (body_stage hp P hO hgo hx).bind fun st h ↦ ?_
  rcases h with h | h
  · exact (rets_stage hp P st h).mono fun _ ↦ .inl
  · exact .done _ (.inr h)

/-- **`walk::<Segment>::{closure#17}` meets its contract**, with 96 bytes of stack above its
callees'. -/
theorem readK_spec (hp : Placed SegmentClosure17.code k) {rt : Runtime} {S : Nat}
    (hO : OverSpec rt S) (hgo : GrowOneSpecFor Arith.Reads.RC.pendGrowLabel 8 4 rt S) :
    ReadKSpec rt (S + 96) := by
  intro σ h s pg pgt ga n gh tb m0 hpre
  rw [show Kraken.label! readKLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have main := call_stage (c := ⟨rt, S, σ, h, s, pg, pgt, ga, n, gh, tb, m0⟩) hp hpre hO hgo
  dsimp only at main ⊢
  -- `read`'s result opaque: the two posts' matches are compared without computing it.
  generalize s.read (u32Arg m0 .r8) = r at main ⊢
  generalize inK r.1 = y at main ⊢
  cases y <;> exact main

/-- **`{closure#17}`** from `Segment::over`'s contract and the runtime's. -/
theorem readK_of_contracts {rt : Runtime} {S0 S ku kf off : Nat}
    {tb cell : BitVec 64} (hp : Placed SegmentClosure17.code k)
    (hpu : Placed ProverX64V3Clmul.Std.RawVecGrowOne4.code ku)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : ProverAsm.Runtime.Contracts rt S0 tb cell off) (hO : OverSpec rt S)
    (hS : S0 + 128 ≤ S) : ReadKSpec rt (S + 96) :=
  readK_spec hp hO (ProverAsm.Runtime.X64.OfContracts.u8u32GrowOne_of_contracts hpu hpf hc hS)

#guard_axioms readK_spec
#guard_axioms readK_of_contracts

end

end ProverX64V3Clmul.Execute.SegWalk.ReadK
