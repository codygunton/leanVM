module

public import ProverAsm.Whir.Rec.Return.Names
public import ProverAsm.Whir.Rec.Last.Stretch
public import ProverAsm.Whir.Rec.Grind.Stretch
import all ProverAsm.Whir.Rec.Return.Walks
import ProverAsm.Whir.Rec.Last.Edges
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The returns without a nonce (x86-64)

- `span_drop`: the `tracing` span of no subscriber at 400 is dropped, before block `_1381`.
- `last_none`: from the no-nonce end of the last level (directive 8212) to the return.
- `level_none`: from that of an earlier level (directive 7890) to the return.

Both return 1 in AL, `Err(GrindFailed)`, with the transcript as it was where the level called `grind`.
-/

namespace ProverAsm.Whir.Rec.Return

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

public section

theorem wS_ok : writesWithin wS1.S0 [(0, 0, 8)] = true ∧ wS1.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wS1.S0.reg .rdi = some (.ptr 0 (400 + 8 : Nat)) ∧ wS1.S0.reg .rbp = some (.reg .rbp) ∧
    writesWithin wS0.S0 [(0, 0, 8)] = true ∧ wS0.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wS0.S0.reg .rdi = some (.ptr 0 (400 + 8 : Nat)) ∧ wS0.S0.reg .rbp = some (.lit 0) := by decide +kernel

theorem wB_ok : writesWithin wB.S0 [] = true ∧ wB.S0.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ wB.S0.reg .rbp = some (.bin .merge .W8 (.reg .rbp) (.lit 1)) := by decide +kernel

theorem low_byte {x : BitVec 64} (h : x.setWidth 8 = 1) : x.toNat % 256 = 1 := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_setWidth] at this

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {p : BitVec 64} {m0 : MachineData}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k kd : Nat} {st s0 : MachineState} {R : MachineState → Prop}

/-- **The span at 400 is dropped.** From directive 8212 RBP stays, from 8210 it is set to 0. -/
theorem span_drop (hp : Placed recCode k) (hpd : Placed spanCode kd) (H : Home rt S σ T pool wp tb cell sc blocks p m0) (hAr : Args σ T pool wp tb cell sc blocks p m0 8) (hS : 40 + (recFrame + 8) ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks p m0 σ' lines own st.data) (w : FrWord m0 400 2 st.data) {z : Bool} (hpc : st.pc = Host.addrOf (k + if z then 8210 else 8212)) (hr : Reaches s0 st)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks p m0 st.data.dmem own recFrame σ' lines own [] st'.data → st'.pc = Host.addrOf (k + 8215) → reg st'.data .rbp = (if z then 0 else reg st.data .rbp) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have hw : run recCode jtR cutsR (atN (if z then 8210 else 8212)).i (atN (if z then 8210 else 8212)).S = some [⟨[], if z then wS0.S0 else wS1.S0, .call spanL 8215⟩] := by
    cases z
    · exact wS1
    · exact wS0
  obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4⟩ := wS_ok
  have hx : writesWithin (if z then wS0.S0 else wS1.S0) [(0, 0, 8)] = true ∧ (if z then wS0.S0 else wS1.S0).reg .rsp = some (.ptr 0 (0 : Nat)) ∧ (if z then wS0.S0 else wS1.S0).reg .rdi = some (.ptr 0 (400 + 8 : Nat)) ∧
      (if z then wS0.S0 else wS1.S0).reg .rbp = some (if z then .lit 0 else .reg .rbp) := by
    cases z
    · exact ⟨a1, a2, a3, a4⟩
    · exact ⟨b1, b2, b3, b4⟩
  generalize (if z then wS0.S0 else wS1.S0) = U at hw hx
  obtain ⟨c1, c2, c3, c4⟩ := hx
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA : WideAt m0 recFrame [] (atN (if z then 8210 else 8212)) g := rfl
  refine seg_walk H hS8 hp hk hw hA (none_extra H _) hpc (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun s1 hl1 hr1 ↦ ?_, trivial⟩
  obtain ⟨hM1, -, rg1, rp1⟩ := seg_leaf (own1 := own) H hAr hS8 hk hA (none_extra H _) (fun _ h ↦ h) hl1 (f' := recFrame + 8) (o := 0) c2 (by omega) c1 fun p hp' ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    exact .inl ⟨rfl, by decide⟩
  have hM1 : Mid rt S σ T pool wp tb cell sc blocks p m0 st.data.dmem own (recFrame + 8) σ' lines own [] s1.data := Mid.drop0 (by simpa using hM1)
  have g1 : reg s1.data .rdi = fr m0 400 := rp1 .rdi c3
  have hst : StackOk s1.data 40 := (hM1.kept.rtPre H (by omega) (Sr := 40) (by omega)).1
  obtain ⟨n1, n2⟩ := frame_nat H hM1.kept hS8 (o := 400) (by decide)
  have hrs := H.rsp
  have hsubr : (rspOf s1.data - BitVec.ofNat 64 40).toNat = (rspOf m0).toNat - (recFrame + 8) - 40 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), n2]
  have hsp := span_spec hpd hst (by rw [g1]; exact hM1.word w rfl (by decide)) (by rw [g1]; unfold NoWrap; omega) (by rw [g1]; unfold Apart; omega)
  rw [show (⟨s1.data, Kraken.label! spanL⟩ : MachineState) = s1 from by rw [← hl1.2.2.1]] at hsp
  refine (eventually_reaches hsp).bind fun s2 ⟨hQ, hr12⟩ ↦ cont s2 (hM1.quiet H hAr (by omega) hQ) (hQ.pc.trans hl1.2.2.2) ((hQ.saved.1 .rbp rfl).trans ((rg1 .rbp c4).trans ?_)) (hr1.trans hr12)
  cases z <;> rfl

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData}
  {lines : Nat → BitVec 64 × Nat} {Bo Bz Bm Bw Br K : List (BitVec 64 × Nat)} {k kd i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {st : MachineState} {ps : ProverState} {al t1 t2 : Nat}

/-- **From block `_1381` to the return**, from `Tail`. -/
theorem tail_return (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 8)
    (hSr : Sr + (recFrame + 8) ≤ S) (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines (tailOwn Bo Bz Bm Bw Br K) st.data) (h : Tail a m0 ps al t1 t2 Bo Bz Bm Bw Br K st.data)
    (hbp : (reg st.data .rbp).toNat % 256 = al) (hpc : st.pc = Host.addrOf (k + 8215)) : Eventually (step1 Host.exe) (RecReturned rt S σ T pool wp tb cell sc a m0 ps al) st :=
  frees_return hp hfree H hAr hSr hk h.transcript h.tag1 h.tag2 h.opened h.stack h.msg h.tables h.rs hbp hpc

/-- **The last level's end without a nonce**, from directive 8212. Conditions not shown together: no state is given here that meets all the premises. -/
theorem last_none (hp : Placed recCode k) (hpd : Placed spanCode kd) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hS40 : 40 + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h : Last.NoNonceLast k rt S σ T pool wp tb cell sc a W m0 i level before st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ s, ProverAsm.Model.Whir.Recursive.lastSent keccakF1600 a.levels (recStart a W) i = some s ∧ s.ps.grind keccakF1600 Whir.queryGrindingBits = none ∧
      RecReturned rt S σ T pool wp tb cell sc a m0 s.ps 1 st') st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨hpc, -, hbp, w400, σ1, own, s, h1, h2, hB, hO⟩ := h
  rw [← List.append_nil (openedBufs a m0 i st.data)] at hB
  obtain ⟨t1, t2, Bo, Bz, Bm, Bw, Br, K, Bx, lines', ex, hk, hT⟩ := tail_of_base hE hB hO
  obtain rfl := List.map_eq_nil_iff.mp ex
  rw [List.nil_append] at hk
  refine span_drop hp hpd H hAr hS40 hk w400 (z := false) hpc (.refl st) fun s1 M p1 b1 _ ↦ ?_
  have M := M.less (own2 := K) fun b hb ↦ by simp [tailOwn, hb]
  exact (tail_return hp hfree H hAr hSr M.kept (hT.move M) (by rw [b1]; exact low_byte hbp) p1).mono fun _ h ↦ ⟨s, h1, h2, h⟩

/-- **The equality table and the new commitment are freed**, from directive 7890, then BPL is 1. -/
theorem free_fresh (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 8)
    (hSr : Sr + (recFrame + 8) ≤ S) {B1 B2 B3 B4 B5 D : List (BitVec 64 × Nat)} (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines (B1 ++ (B2 ++ (B3 ++ (B4 ++ (B5 ++ D))))) st.data)
    (hK : ∀ b ∈ K, b ∈ D) {t : Nat} (ht : t < 2) (w : FrWord m0 2688 t st.data) (e1 : B1.map (·.1) = frBuf m0 2104 2112 st.data) (e2 : B2.map (·.1) = frBuf m0 2760 2768 st.data) (e3 : B3.map (·.1) = frBuf m0 2784 2792 st.data)
    (e4 : B4.map (·.1) = frBuf m0 2736 2744 st.data) (e5 : B5.map (·.1) = frBuf m0 2808 2816 st.data) (hpc : st.pc = Host.addrOf (k + 7890)) {R : MachineState → Prop}
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem K recFrame σ'' lines D [] st'.data → st'.pc = Host.addrOf (k + 8215) → (reg st'.data .rbp).toNat % 256 = 1 →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  have M0 : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem K recFrame σ' lines (B1 ++ (B2 ++ (B3 ++ (B4 ++ (B5 ++ D))))) [] st.data := (Mid.start hk).less fun b hb ↦ by simp [hK b hb]
  refine free_one hp hfree H hAr hSr (x := (7890, 2104, 2112, 7895)) (by decide) M0 (fun b hb ↦ by simp [hK b hb]) e1 hpc (.refl st) fun s1 σ1 M1 p1 _ r1 ↦ ?_
  refine free_one hp hfree H hAr hSr (x := (7895, 2760, 2768, 7900)) (by decide) M1 (fun b hb ↦ by simp [hK b hb]) e2 p1 r1 fun s2 σ2 M2 p2 _ r2 ↦ ?_
  refine free_one hp hfree H hAr hSr (x := (7900, 2784, 2792, 7905)) (by decide) M2 (fun b hb ↦ by simp [hK b hb]) e3 p2 r2 fun s3 σ3 M3 p3 _ r3 ↦ ?_
  have word : ∀ {u : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem K recFrame σ3 lines (B4 ++ (B5 ++ D)) [] u.data → u.pc = Host.addrOf (k + 7911) → Reaches st u →
      Eventually (step1 Host.exe) R u := fun M4 p4 r4 ↦ by
    refine free_one hp hfree H hAr hSr (x := (7911, 2736, 2744, 7916)) (by decide) M4 (fun b hb ↦ by simp [hK b hb]) e4 p4 r4 fun s5 σ5 M5 p5 _ r5 ↦ ?_
    refine free_one hp hfree H hAr hSr (x := (7916, 2808, 2816, 7921)) (by decide) M5 hK e5 p5 r5 fun s6 σ6 M6 p6 _ r6 ↦ ?_
    let g := gv s6.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
    have hA : WideAt m0 recFrame [] (atN 7921) g := rfl
    obtain ⟨a1, a2, a3⟩ := wB_ok
    refine seg_walk H hS hp M6.kept wB hA (none_extra H _) p6 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ r6 ⟨fun s7 hl _ ↦ ?_, trivial⟩
    obtain ⟨M7, -, rg, -⟩ := seg_leaf H hAr hS M6.kept hA (none_extra H _) M6.sub hl (f' := recFrame) (o := 8) a2 (by omega) a1 fun p hp' ↦ absurd hp' List.not_mem_nil
    exact cont s7 σ6 (by simpa [frOf] using M6.trans_keep M7) hl.2.2 (low_byte (by rw [rg .rbp a3]; exact Last.merge_one _))
  let g := gv s3.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, BitVec.ofNat 64 t]
  have hA : WideAt m0 recFrame [] (atT 7905 2688) g := rfl
  refine seg_walk H hS hp M3.kept wT0 hA (none_extra H _) p3 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ r3 ⟨fun s4 hl r4 ↦ ?_, fun s4 hl r4 ↦ ?_, fun s4 hl r4 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inl ⟨rfl, Nat.le_add_left _ _, word_nat (M3.word w rfl (by decide))⟩⟩
  swap
  · exfalso
    have c1 : ((!CmpOp.apply .eq .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1)) = true) := hl.2.1.1
    have c2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 t)) (BitVec.ofNat 64 0) = false := hl.2.1.2.1
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact absurd c2 (by decide)
    · exact absurd c1 (by decide)
  all_goals
    obtain ⟨M4, -, -, -⟩ := seg_leaf H hAr hS M3.kept hA (none_extra H _) M3.sub hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    exact word (by simpa [frOf] using M3.trans_keep M4) hl.2.2 r4

/-- **An earlier level's end without a nonce**, from directive 7890. Conditions not shown together: no state is given here that meets all the premises. -/
theorem level_none (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h : Grind.NoNonceAt k rt S σ T pool wp tb cell sc a W m0 i level next before s z st) :
    Eventually (step1 Host.exe) (RecReturned rt S σ T pool wp tb cell sc a m0 s.ps 1) st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨hpc, -, -, σ1, own, hB, hC⟩ := h
  obtain ⟨t1, t2, Bo, Bz, Bm, Bw, Br, K, Bx, lines', ex, hk, hT⟩ := tail_of_base hE hB hC.opened
  obtain ⟨b, hcom⟩ := hC.fresh
  have htag : wordOf st.data.dmem (fr m0 2688) 8 < 2 := hcom.1.1
  have htagW : FrWord m0 2688 (wordOf st.data.dmem (fr m0 2688) 8) st.data := by
    obtain ⟨-, -, -, deep, maxG, -, -, -, -, hx⟩ := hcom.1.2.1
    unfold FrWord
    rcases hx with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;> exact (usize_word h0).symm ▸ ProverAsm.Bus.X64.wordAt_of_usizeAt h0
  unfold freshBufs laterBufs at ex
  rw [ite_eq_left htag] at ex
  obtain ⟨B1, Bx, rfl, e1, ex⟩ := List.map_eq_append_iff.mp ex
  obtain ⟨Bx, B5, rfl, ex, e5⟩ := List.map_eq_append_iff.mp ex
  obtain ⟨Bx, B3, rfl, ex, e3⟩ := List.map_eq_append_iff.mp ex
  obtain ⟨B4, B2, rfl, e4, e2⟩ := List.map_eq_append_iff.mp ex
  have hk := ProverAsm.Whir.Rec.Rounds.kept_sub hk (own' := B1 ++ (B2 ++ (B3 ++ (B4 ++ (B5 ++ tailOwn Bo Bz Bm Bw Br K))))) (fun b hb ↦ by simp only [List.mem_append] at hb ⊢; tauto)
    ((List.Perm.nodup_iff (List.perm_iff_count.mpr fun x ↦ by simp only [List.count_append]; omega)).mp (own_nodup hk.own hk.la))
  refine free_fresh hp hfree H hAr hSr (K := K) hk (fun b hb ↦ by simp [tailOwn, hb]) htag htagW e1 e2 e3 e4 e5 hpc fun s1 σ2 M p1 b1 ↦ ?_
  exact tail_return hp hfree H hAr hSr M.kept (hT.move M) b1 p1

end

#guard_axioms last_none
#guard_axioms level_none

end

end ProverAsm.Whir.Rec.Return
