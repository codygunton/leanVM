module

public import ProverAsm.Bus.X64.BodyKit.Heap
public import ProverX64V3Clmul.Mle.EqTab.Contract
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Mle.FillTab.Bridge
import ProverAsm.Bus.X64.BodyKit.Transcript
import ProverAsm.Runtime.Fragment
import ProverAsm.Mle.Eq
import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Bus.X64.TableInputs.Powers
import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Heavy

/-!
# `eq_table`, called by the body

- `eqRo`, `EqEntry`: the read-only data of `eq_table` and of its job, and what the entry says of it.
- `EqTableAbort`: `eq_table` returns, or an allocation was refused.
- `eq_parts`: what the dispatch inside it asks (`DispParts`), at a call from the body.
- `ro_area`: bytes that the call only reads, as `eq_table` asks them of what it reads.
- `eq_table_step`: the call: the three words of the result in the frame, the table in a new held block.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus
open ProverX64V3Clmul.Mle.FillTab (DispAt DispParts mleDisp mleDisp_it vtLabel)
open ProverAsm.Runtime (fillConst)
open ProverAsm.Runtime (fillTrampoline)
open ProverX64V3Clmul.Mle.EqTab (EqTabPre EqTabPost)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open LeanVM.Parameters

@[expose] public section

/-- `eq_table`'s name. -/
abbrev eqTableLabel : Label := ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel

/-- The constants of `eq_table` and of its job. -/
def eqConsts : List (Label × List UInt8) := (oneLabel, wordsLE [1, 0, 0]) :: eqRodata

/-- **The read-only data of `eq_table`**: its job's vtable, the `tls_index` of `IN_TASK`, its constants. -/
def eqRo [Kraken.Labels] : List (BitVec 64 × Nat) := vtableRegions (dispatchVtables fillEqVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ tableRegions eqConsts

/-- **What the entry says of that data** and of `IN_TASK`. -/
structure EqEntry [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks rw : List (BitVec 64 × Nat)) (m0 : MachineData) : Prop where
  tbs : sc.tbs 0 = tb
  task : ¬ DispatchReads pool wp T cell m0.dmem (tb + addrOf inTaskDtpoffLabel) ∧ GotApart (tb + addrOf inTaskDtpoffLabel) 1 ∧ (2 ≤ T → ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel))
  ro : RoAt S σ T pool wp tb cell sc blocks rw m0 eqRo
  offPool : OffPool σ T pool wp cell sc m0 eqRo
  got : ∀ t ∈ eqRo, GotApart t.1 t.2
  tables : TablesAt m0 S eqConsts
  vt : VtablesAt m0.dmem fillEqVtables
  tls : TlsIndexAt m0.dmem (addrOf inTaskTlsIndexLabel)
  panic : NoWrap (addrOf globalPanicCountLabel) 8
  few : FewThreads T

/-- **`eq_table` returns, or an allocation was refused.** -/
def EqTableAbort [Host] (rt : Runtime) (Sc : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  ∀ X : ProverX64V3Clmul.Mle.FillTab.Disp, X.tb = tb → X.cell = cell → X.off = off → FewThreads X.T → ∀ S σ lines D r,
    SpecOrAbort (Kraken.label! eqTableLabel) (EqTabPre rt S Sc σ X lines D r) (EqTabPost rt S σ X lines D r)

end

public section

section
variable [LocalArea] [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own rs : List (BitVec 64 × Nat)}

omit [LocalArea] in
theorem eqRo_pos : ∀ t ∈ eqRo, 0 < t.2 := by
  intro t ht
  simp only [eqRo, eqConsts, eqRodata, tableRegions, vtableRegions, dispatchVtables, fillEqVtables, tlsIndexRegions, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | rfl) | rfl | rfl | rfl | rfl
  · exact Nat.succ_pos _
  · exact Nat.succ_pos _
  all_goals
    show 0 < List.length _
    decide

omit [LocalArea] in
theorem const_mem : (addrOf fillConst, 32) ∈ tableRegions eqConsts :=
  List.mem_map.mpr ⟨(".LCPI759_0", reduceNibbles ++ reduceNibbles), by simp [eqConsts, eqRodata], by
    rw [show (reduceNibbles ++ reduceNibbles).length = 32 by decide]; rfl⟩

/-- **What the dispatch of `eq_table` asks**, at a call from the body that lends the regions `rs`. -/
theorem eq_parts (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (Q : EqEntry S σ T pool wp tb cell sc blocks rw m0)
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own m) (hSr : Sr + LocalArea.bytes + 112 ≤ S) (hrt : RtPre rt Sr σ' m) (hL : Lent S Sr rw own m0 m rs) (hpos : ∀ r ∈ rs, 0 < r.2)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) :
    DispParts rt Sr σ' T pool wp cell { sc with lines := lines' } ((tb + addrOf inTaskDtpoffLabel, 1) :: rs) eqRo eqRo m := by
  have hdp := H.depth
  have hS : 48 ≤ S := by omega
  have hf : 8 ≤ depth m0 + 8 := by omega
  have hSf : Sr + (depth m0 + 8) ≤ S := by omega
  obtain ⟨t1, t2, t3, t4, t5⟩ := h.task_now H Q.task.1 hf hSf
  have self : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := inRange_self Nat.one_pos
  have only : ∀ q, InRange (tb + addrOf inTaskDtpoffLabel) 1 q → q = tb + addrOf inTaskDtpoffLabel := fun q hq ↦ by
    have e := eq_add_off (a := tb + addrOf inTaskDtpoffLabel) (q := q)
    rw [show (q - (tb + addrOf inTaskDtpoffLabel)).toNat = 0 by have : (q - (tb + addrOf inTaskDtpoffLabel)).toNat < 1 := hq; omega] at e
    rw [← e]; exact BitVec.add_zero _
  have hw1 : NoWrap (tb + addrOf inTaskDtpoffLabel) 1 := by unfold NoWrap; have := (tb + addrOf inTaskDtpoffLabel).isLt; omega
  have hreg := hL.regionsRo H h hS hf hSf (fun r hr h0 ↦ absurd (hpos r hr) (by omega)) hp Q.ro Q.got eqRo_pos fun r hr h0 ↦ absurd (hpos r hr) (by omega)
  have hsh := hL.sharedApart H h hS hf hSf Q.offPool
  have htl := Q.ro.tlsIndexAt H h (t := addrOf inTaskTlsIndexLabel) (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))) Q.tls
  have hvm : (addrOf vtLabel, vtableCall + 8) ∈ eqRo := List.mem_append_left _ (List.mem_append_left _ (by simp [vtableRegions, dispatchVtables, fillEqVtables, vtLabel, fillEqVtableLabel]))
  have htab := (Q.ro.sub (ts' := tableRegions eqConsts) fun r hr ↦ List.mem_append_right _ hr).tablesAt H h hf hSf Q.tables
  have hcon := htab (".LCPI759_0", reduceNibbles ++ reduceNibbles) (by simp [eqConsts, eqRodata])
  have hmem : ∀ q (l : List (BitVec 64 × Nat)), InRegions ((tb + addrOf inTaskDtpoffLabel, 1) :: l) q → q = tb + addrOf inTaskDtpoffLabel ∨ InRegions l q := fun q l ⟨r, hr, hin⟩ ↦
    (List.mem_cons.mp hr).elim (fun e ↦ .inl (only q (by rw [e] at hin; exact hin))) fun hr ↦ .inr ⟨r, hr, hin⟩
  exact {
    rt := hrt
    ready := h.ready
    regions := by
      refine ⟨⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, hreg.1.2⟩⟩, hreg.2.1, fun t ht r hr ↦ ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨offStack_of H h hf hSf hw1 (fun q hq ↦ only q hq ▸ t3) (fun h ↦ absurd h Nat.one_ne_zero), fun i hi ↦ ?_, Q.task.2.1⟩
          show ¬ σ'.own (tb + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 i)
          rw [only _ (inRange_lt' hi)]; exact t2
        · exact hreg.1.1 r hr
      · exact Fragment.apart_of_disjoint Nat.one_pos (hpos r hr) hw1 (hL r hr).1 fun q h1 h2 ↦ (hL.now H h hS ⟨r, hr, h2⟩).2.2.2.2.1 (only q h1)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact Fragment.apart_of_disjoint (eqRo_pos t ht) Nat.one_pos (Q.ro.off t ht).1 hw1 fun q h1 h2 ↦ (Q.ro.free q ⟨t, ht, h1⟩).2.2.2 (only q h2)
        · exact hreg.2.2 t ht r hr
    scratchPre := fun q hq hx ↦ (hmem q _ hx).elim (fun e ↦ t4 (e ▸ hq)) fun hx ↦ hL.scratchPre H h hS Q.ro q hq hx
    shared := by
      obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsh
      refine ⟨s1, s2, s3, fun q hq ↦ ?_, fun h2 q hq ↦ ?_, s6⟩
      · obtain ⟨a1, a2, a3, a4⟩ := s4 q hq
        refine ⟨a1, a2, a3, fun ⟨r, hr, hin⟩ ↦ ?_⟩
        rcases List.mem_append.mp hr with hr | hr
        · exact a4 ⟨r, List.mem_append_left _ hr, hin⟩
        · exact (hmem q _ ⟨r, hr, hin⟩).elim (fun e ↦ t5 (e ▸ hq)) fun ⟨r, hr, hin⟩ ↦ a4 ⟨r, List.mem_append_right _ hr, hin⟩
      · obtain ⟨a1, a2, a3, a4, a5⟩ := s5 h2 q hq
        exact ⟨a1, a2, a3, a4, fun r hr hin ↦ (List.mem_cons.mp hr).elim (fun e ↦ absurd (only q (by rw [e] at hin; exact hin) ▸ hq) (Q.task.2.2 h2)) fun hr ↦ a5 r hr hin⟩
    rodata := Q.ro.rodataSafe H h
    offStack := fun q hq ↦ h.scr_stack H hf hSf hq
    panicNw := Q.panic
    inTask := by rw [show (Scratches.tbs { sc with lines := lines' } 0) = tb from Q.tbs]; exact h.inTask
    itMem := by rw [show (Scratches.tbs { sc with lines := lines' } 0) = tb from Q.tbs]; exact List.mem_cons_self
    tlsMem := ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩
    tlsWord := htl.2.2
    tlsMapped := htl.1
    vtMem := ⟨hvm, hvm⟩
    vt := (Q.ro.sub (ts' := vtableRegions (dispatchVtables fillEqVtables)) fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)).vtablesAt H h Q.vt (vtLabel, fillTrampoline)
      (by simp [fillEqVtables, vtLabel, fillTrampoline, fillEqVtableLabel])
    constMem := ⟨List.mem_append_right _ const_mem, List.mem_append_right _ const_mem⟩
    const := ⟨ProverX64V3Clmul.Mle.FillTab.wordAt_fillConst (show BytesAt m.dmem (addrOf fillConst) layersShuffleBytes from hcon.1.1), hcon.1.2⟩ }

/-- **Bytes that the call only reads**, as `eq_table` asks them of what it reads: off the dispatch's shared bytes. -/
theorem ro_area (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (Q : EqEntry S σ T pool wp tb cell sc blocks rw m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own m)
    (hSr : Sr + LocalArea.bytes + 112 ≤ S) {ts : List (BitVec 64 × Nat)} (R : RoAt S σ T pool wp tb cell sc blocks rw m0 ts) (hO : OffPool σ T pool wp cell sc m0 ts) (hx : ∀ q, InRegions ts q → ¬ InRegions eqRo q)
    (ht : 2 ≤ T → ∀ q, InRegions ts q → ¬ ThreadRo q) {r : BitVec 64 × Nat} (hr : r ∈ ts) (hg : GotApart r.1 r.2) {n : Nat} (hn : n ≤ r.2) :
    ProverX64V3Clmul.Mle.FillTab.Area Sr σ' (mleDisp T pool wp cell { sc with lines := lines' } σ'.thr) lines' m r.1 n := by
  have hX : (mleDisp T pool wp cell { sc with lines := lines' } σ'.thr).it = tb + addrOf inTaskDtpoffLabel := by rw [mleDisp_it]; exact congrArg (· + _) Q.tbs
  have hin : ∀ i < n, InRegions ts (r.1 + BitVec.ofNat 64 i) := fun i hi ↦ ⟨r, hr, inRange_lt' (by omega)⟩
  have hnw := (R.off r hr).1
  have now := fun i hi ↦ R.now H h (hin i hi)
  refine ⟨fun i hi ↦ (now i hi).2.1, by unfold NoWrap at hnw ⊢; omega, fun i hi hx ↦ (now i hi).2.2.2.2.2 (stk_ret H (h.callee_ret H (by omega) (by have := H.depth; omega) hx)), ProverX64V3Clmul.Runtime.GotApart.mono hg fun p hp ↦ ?_, fun i hi ↦ ⟨(now i hi).2.2.1, fun hq ↦ ?_⟩⟩
  · unfold InRange at hp ⊢; omega
  · obtain ⟨-, -, -, hsc, -, -⟩ := now i hi
    have hi' := hin i hi
    have hsh : ¬ (DispatchReads pool wp T cell m.dmem (r.1 + BitVec.ofNat 64 i) ∨ WorkerMem σ' wp T sc.tbs m.dmem (r.1 + BitVec.ofNat 64 i)) := fun hx ↦ hO _ hi' (h.shared_back hx)
    have hit := (R.free _ hi').2.2.2
    have only : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 (r.1 + BitVec.ofNat 64 i) := fun hx ↦ hit (ProverX64V3Clmul.Mle.FillTab.eq_of_inRange_one hx)
    have hvm : (addrOf vtLabel, vtableCall + 8) ∈ eqRo := List.mem_append_left _ (List.mem_append_left _ (by simp [vtableRegions, dispatchVtables, fillEqVtables, vtLabel, fillEqVtableLabel]))
    have hro := hx _ hi'
    generalize r.1 + BitVec.ofNat 64 i = q at *
    unfold ProverX64V3Clmul.Mle.FillTab.Disp.Shared ProverX64V3Clmul.Mle.FillTab.Disp.W ProverX64V3Clmul.Runtime.PubBytes at hq
    rw [hX] at hq
    rcases hq with (⟨hT, hpm | hl⟩ | hq | ⟨j, hj, hl⟩) | (hs | hq | hcl) | hq | ⟨j, hj, hcl⟩ | hq | hq | hq | ⟨hT, hq⟩
    · exact hsh (.inl (.inl hpm))
    · exact hsh (.inr (ProverX64V3Clmul.Mle.FillTab.Disp.late_work hT hl))
    · exact only hq
    · exact hsc ⟨_, ProverX64V3Clmul.Mle.FillTab.line_mem { sc with lines := lines' } hj, hl⟩
    · exact hsh (.inl (ProverX64V3Clmul.Mle.FillTab.DispParts.statics_reads hs))
    · exact only hq
    · exact hsh (.inl (.inr (.inr (.inr (.inl hcl)))))
    · exact hro ⟨(addrOf inTaskTlsIndexLabel, 16), List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), hq⟩
    · exact hsc ⟨_, ProverX64V3Clmul.Mle.FillTab.cell_mem { sc with lines := lines' } hj, hcl⟩
    · exact hro ⟨_, hvm, ProverX64V3Clmul.Mle.FillTab.inRange_of_sub (Q.ro.off _ hvm).1 (by decide) (Nat.le_refl _) hq⟩
    · exact hro ⟨_, List.mem_append_right _ const_mem, hq⟩
    · exact hsh (.inr hq)
    · exact ht hT _ hi' hq

omit [LocalArea] [Kraken.Labels] in
/-- **The table's elements**, each by its three words. -/
theorem eq_elems {d : DataMem} {a : BitVec 64} {r : List E} (hw : NoWrap a (24 * 2 ^ r.length)) (h : ∀ x < 2 ^ r.length, ProverX64V3Clmul.Mle.EqEval.EAt d (a + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x)) :
    EsAt d a (LeanVM.Prover.eqTable r).toList := by
  have hs : (LeanVM.Prover.eqTable r).toList.length = 2 ^ r.length := by rw [ProverAsm.Mle.eqTable_eq, Array.length_toList, Array.size_ofFn]
  refine ProverAsm.Bus.X64.TableInputs.esAt_of_elems (by rw [hs]; exact hw) fun i hi ↦ ?_
  have hi' : i < 2 ^ r.length := hs ▸ hi
  have e : (LeanVM.Prover.eqTable r).toList[i] = ProverAsm.Mle.eqWeight r i := by simp [ProverAsm.Mle.eqTable_eq]
  have hw' : NoWrap (a + BitVec.ofNat 64 (24 * i)) 24 := by unfold NoWrap at hw ⊢; rw [toNat_add_ofNat _ _ (by omega)]; omega
  rw [e]
  exact ⟨hw', by simpa using ProverX64V3Clmul.Mle.MleEval.bytes_of_eAt hw' (h i hi')⟩

end

section
variable [LocalArea] [Host] {rt : Runtime} {S Sc : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop} {r : List E} {o : Nat}

/-- The stack of `eq_table`, for fewer than 59 variables. -/
@[expose] def eqStack (Sc : Nat) : Nat := Sc + 1504

/-- **`eq_table`** of the elements `r`, in memory that the dispatch leaves (`hA`: from `eq_parts` for a held block, from `ro_area` for a region that the call only reads): its `Vec` is at the word `o` of the frame, its table in a new held block. -/
theorem eq_table_step (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (Q : EqEntry S σ T pool wp tb cell sc blocks rw m0) (hspec : EqTableAbort rt Sc tb cell sc.off) (hSc : 160 ≤ Sc)
    (hS : eqStack Sc + LocalArea.bytes + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! eqTableLabel)
    (hdi : reg st.data .rdi = gf m0 o) (ho : o + 24 ≤ LocalArea.bytes) (hdx : reg st.data .rdx = BitVec.ofNat 64 r.length) (hlen : r.length < 59) (hr : EsAt st.data.dmem (reg st.data .rsi) r)
    (hA : ProverX64V3Clmul.Mle.FillTab.Area (eqStack Sc) σ' (mleDisp T pool wp cell { sc with lines := lines' } σ'.thr) lines' st.data (reg st.data .rsi) (24 * r.length)) (hap : Apart (gf m0 o) 24 (reg st.data .rsi) (24 * r.length) ∨ r.length = 0) (hs : Reaches s0 st) (stop : ∀ st', Reaches st st' → AllocAbort st' → R st')
    (cont : ∀ st' σ'' lines'' buf, KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines'' ((buf, 24 * 2 ^ r.length) :: own) st'.data → After m0 rw s0 st eqTableLabel [(o, o + 24)] own st' →
      WordAt st'.data.dmem (gf m0 o) 8 (2 ^ r.length) → WordAt st'.data.dmem (gf m0 (o + 8)) 8 buf.toNat → WordAt st'.data.dmem (gf m0 (o + 16)) 8 (2 ^ r.length) →
      EsAt st'.data.dmem buf (LeanVM.Prover.eqTable r).toList → buf ≠ 0 → buf.toNat % 8 = 0 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hdp := H.depth
  have hrsp := H.rsp
  have hroom := H.room
  unfold eqStack at hS
  set Sr := eqStack Sc with hSrd
  have hSr : Sr + LocalArea.bytes + 112 ≤ S := by rw [hSrd]; unfold eqStack; omega
  have hrt := h.rtPre H (Sr := Sr) (by omega) (by omega)
  have hN : 0 < 2 ^ r.length := Nat.two_pow_pos _
  -- The regions that the call gets.
  let rs : List (BitVec 64 × Nat) := [(gf m0 o, 24)]
  have frm : ∀ q, InRange (gf m0 o) 24 q → Mine S rw own m0 q ∧ ¬ scratchRet st.data Sr q := fun q hq ↦ by
    obtain ⟨i, hi, rfl, -⟩ := gf_in hq ho
    have h5 := H.gf_nat (o := i) (by omega)
    exact ⟨.inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩, gf_ret H h.rsp hSr hi⟩
  have hL : Lent S Sr rw own m0 st.data rs := fun x hx ↦ by
    rw [List.mem_singleton.mp hx]
    exact ⟨gf_wrap H ho, frm⟩
  have hpos : ∀ x ∈ rs, 0 < x.2 := fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact Nat.succ_pos _
  have hpw : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_singleton _ _
  have P := eq_parts H Q h hSr hrt hL hpos hpw
  set X := mleDisp T pool wp cell { sc with lines := lines' } σ'.thr with hX
  have hit : X.it = tb + addrOf inTaskDtpoffLabel := by rw [hX, mleDisp_it]; exact congrArg (· + _) Q.tbs
  have hmap : ∀ i < 24, (st.data.dmem.get? (gf m0 o + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by rw [← gf_add]; exact h.stk_map H (gf_slot H (by omega))
  have table : ∀ t ∈ eqConsts, TableAt st.data Sr t := (Q.ro.sub (ts' := tableRegions eqConsts) fun r hr ↦ List.mem_append_right _ hr).tablesAt H h (by omega) (by omega) Q.tables
  have tro : ∀ t ∈ eqConsts, ∀ n ≤ t.2.length, ProverX64V3Clmul.Mle.FillTab.AreaRo Sr σ' X lines' st.data (Kraken.label! t.1).toBitVec n := fun t ht n hn ↦
    P.areaRo (t := ((Kraken.label! t.1).toBitVec, t.2.length)) (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) hn fun i hi ↦ (table t ht).2.1 i (by omega)
  have hone := table (oneLabel, wordsLE [1, 0, 0]) (by simp [eqConsts])
  have h32 := table (".LCPI758_0", reduceNibbles ++ reduceNibbles) (by simp [eqConsts, eqRodata])
  have h16 := table (".LCPI758_1", reduceNibbles) (by simp [eqConsts, eqRodata])
  have a1 : ProverX64V3Clmul.Mle.FillTab.AreaRo Sr σ' X lines' st.data (addrOf ProverX64V3Clmul.Mle.FillDbl.oneConst) 16 := tro (oneLabel, wordsLE [1, 0, 0]) (by simp [eqConsts]) 16 (by decide)
  have a2 : ProverX64V3Clmul.Mle.FillTab.AreaRo Sr σ' X lines' st.data (addrOf ProverX64V3Clmul.Mle.FillDbl.spill32) 32 := tro (".LCPI758_0", reduceNibbles ++ reduceNibbles) (by simp [eqConsts, eqRodata]) 32 (by decide)
  have a3 : ProverX64V3Clmul.Mle.FillTab.AreaRo Sr σ' X lines' st.data (addrOf ProverX64V3Clmul.Mle.FillDbl.spill16) 16 := tro (".LCPI758_1", reduceNibbles) (by simp [eqConsts, eqRodata]) 16 (by decide)
  have hpre : EqTabPre rt Sr Sc σ' X lines' (X.W lines' st.data.dmem) r st.data := by
    refine {
      rt := hrt
      df := h.df
      rsp16 := (h.rule H (by omega) (by omega)).1
      hS := by show 64 + (240 * (r.length / 10 + 1) + Sc) ≤ Sc + 1504; omega
      hSc := hSc
      len := hlen
      rdx := hdx
      rAt := ?_
      rA := hA
      out := by rw [hdi]; exact P.area (r := (gf m0 o, 24)) (List.mem_cons_of_mem _ List.mem_cons_self) (fun e ↦ by cases congrArg Prod.snd e) le_rfl hmap
      apOut := by rw [hdi]; exact hap
      one := ?_
      oneA := a1
      s32 := ?_
      s32Al := h32.1.2
      s32A := a2
      s16 := ?_
      s16Al := h16.1.2
      s16A := a3
      disp := P.dispAt
      stack := P.stack
      there := P.there
      dW := fun _ hq ↦ hq }
    · exact ProverX64V3Clmul.Mle.MleEval.esAt_of_flatMap hr.1 hr.2
    · refine wordAt_of_digits (by decide) fun i hi ↦ (hone.1.1 i (Nat.lt_trans hi (by decide))).trans ?_
      rw [← List.getElem?_eq_getElem]
      revert i; decide
    · refine wordAt_of_digits (by decide +kernel) fun i hi ↦ (h32.1.1 i (Nat.lt_of_lt_of_le hi (by decide))).trans ?_
      rw [← List.getElem?_eq_getElem]
      revert i; decide +kernel
    · refine wordAt_of_digits (by decide +kernel) fun i hi ↦ (h16.1.1 i (Nat.lt_of_lt_of_le hi (by decide))).trans ?_
      rw [← List.getElem?_eq_getElem]
      revert i; decide +kernel
  have hrun := hspec X Q.tbs rfl rfl Q.few Sr σ' lines' (X.W lines' st.data.dmem) r st.data hpre
  rw [← hpc] at hrun
  refine (eventually_reaches hrun).bind fun st' ⟨hst, hre⟩ ↦ ?_
  rcases hst with ⟨hpc', hsp, hsv, hdf, hh, σ'', buf, F, w0, w1, w2, hval, hb0, hb8, hlb, hbown, hlive, lines'', hD, hln, hlnB, hsi, hnew⟩ | hst
  swap
  · exact .done _ (stop st' hre hst)
  rw [hdi] at F w0 w1 w2
  have self : InRange buf (24 * 2 ^ r.length) buf := inRange_self (by omega)
  have hbo : ∀ q, InRange buf (24 * 2 ^ r.length) q → σ'.own q ∨ (st.data.dmem.get? q).isNone := fun q hq ↦ by
    have := hbown _ hq
    rwa [eq_add_off] at this
  have hbRt : ∀ q, InRange buf (24 * 2 ^ r.length) q → RtMem σ' T lines' st.data.dmem q := fun q hq ↦ (hbo q hq).imp_right .inl
  have hDR := P.dispatchRt (W := fun q ↦ InRange (gf m0 o) 24 q) (fun q hq ↦ ⟨(gf m0 o, 24), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩) F
    (fun q hq ↦ hq.imp_right fun hq ↦ hq) (fun q hq ↦ hq)
    (fun c hc hn ↦ hlive c hc (h.la.2.2 c hc).2.2.2.2.1 fun i hi e ↦ hn (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩)) hD hsi hln fun c hc hn q hq ↦ by
      rcases hnew c hc (.inl hn) with hx | ⟨i, hi, rfl⟩
      · rw [List.mem_singleton.mp hx] at hq; exact hbRt q hq
      · exact hln i hi q hq
  have only : ∀ q, InRange (tb + addrOf inTaskDtpoffLabel) 1 q → q = tb + addrOf inTaskDtpoffLabel := fun q hq ↦ by
    have e := eq_add_off (a := tb + addrOf inTaskDtpoffLabel) (q := q)
    rw [show (q - (tb + addrOf inTaskDtpoffLabel)).toNat = 0 by have : (q - (tb + addrOf inTaskDtpoffLabel)).toNat < 1 := hq; omega] at e
    rw [← e]; exact BitVec.add_zero _
  have hit' : st'.data.dmem.get? (tb + addrOf inTaskDtpoffLabel) = st.data.dmem.get? (tb + addrOf inTaskDtpoffLabel) := by
    have h1 : WordAt st'.data.dmem X.it 1 0 := hD.pub.inTask
    rw [hit] at h1
    have e1 := h1.byte (i := 0) Nat.one_pos
    have e2 := h.inTask.byte (i := 0) Nat.one_pos
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e1 e2
    exact e1.trans e2.symm
  have hsO : SameOutside st.data.dmem st'.data.dmem fun q ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } st.data q ∨ InRange (gf m0 o) 24 q := fun q hq ↦ by
    by_cases he : q = tb + addrOf inTaskDtpoffLabel
    · rw [he]; exact hit'
    refine F.2.2.2.1 q fun hc ↦ hq ?_
    rcases hc with hc | (hc | hc | hc) | ⟨i, hi, hl⟩ | hc
    · exact .inl (.inr (.inl hc))
    · exact .inl (.inl hc)
    · exact .inr hc
    · unfold ProverX64V3Clmul.Mle.FillTab.Disp.W at hc
      rw [hit] at hc
      rcases hc with ⟨hT, hpm | hl⟩ | hc | ⟨i, hi, hl⟩
      · exact .inl (.inr (.inr (.inr (.inl (.inl hpm)))))
      · exact .inl (.inr (.inr (.inr (.inl (.inr ⟨hT, hl⟩)))))
      · exact absurd (only q hc) he
      · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hl⟩)))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hl⟩)))))
    · exact .inl (.inr (.inr (.inl hc)))
  have hnb : (buf, 24 * 2 ^ r.length) ∉ own := fun hx ↦ by
    have := live_byte h.la (h.own.live _ hx) self
    exact (hbo buf self).elim this.2 (not_none_of_some this.1)
  have hk := h.dispatch H (Sr := Sr) (f' := depth m0) (old := []) (own' := (buf, 24 * 2 ^ r.length) :: own) (by omega) (by omega) hDR
    (fun q hq hm ↦ F.1 q (fun hx ↦ hq (.inl (hx.elim .inl fun h ↦ .inr (.inr h)))) hm) (fun _ hx ↦ absurd hx List.not_mem_nil) hsO (fun q hq ↦ (frm q hq).1)
    (by rw [hsp, h.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]; exact BitVec.sub_add_cancel _ _) hdf hh
    (fun c hc ↦ (List.mem_cons.mp hc).elim (fun e ↦ by
      subst e
      refine .inr ⟨hlb, fun q hq ↦ .inl (hbRt q hq), fun hx ↦ ?_⟩
      obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
      exact hlnB i (List.mem_range.mp hi) buf (by rw [show lineBlock (lines'' i) = _ from e]; exact self) self) fun hc ↦ .inl ⟨hc, List.not_mem_nil⟩)
    (List.nodup_cons.mpr ⟨hnb, own_nodup h⟩)
  have e8 : gf m0 (o + 8) = gf m0 o + 8#64 := gf_add m0 o 8
  have e16 : gf m0 (o + 16) = gf m0 o + 16#64 := gf_add m0 o 16
  refine cont st' σ'' lines'' buf hk ⟨hpc', hs.trans hre, hsv.1, frSame_disp H h hSr hsO fun i hi hq ↦ ?_, ownSame_disp H h (by omega) hsO (fun _ h ↦ h) fun c hc q hq hx ↦ ?_, fun q hq _ ↦ hsO q fun hx ↦ ?_,
      fun C hC st'' hr' ↦ ⟨st, st', ⟨hs, hpc, rfl⟩, hre, hpc', hsp, hC, trivial, hr'⟩⟩ w0 (e8 ▸ w1) (e16 ▸ w2) (eq_elems (F.2.2.1.2.2 _ hlb).2.1 hval) hb0 hb8
  · obtain ⟨i', hi', e, h1, h2⟩ := gf_in hq ho
    have e1 := H.gf_nat (o := i) (by omega)
    have e2 := H.gf_nat (o := i') (by omega)
    rw [e] at e1
    exact ⟨_, List.mem_singleton_self _, by simp only; omega, by simp only; omega⟩
  · obtain ⟨i, hi, rfl, -⟩ := gf_in hx ho
    exact h.own_stk H hc hq (gf_slot H hi)
  · rcases hx with hx | hx
    · rcases h.disp_back hx with hx | hx | hx
      · exact H.stk_blocks (H.stkR.mpr (by have := (h.callee_stk H (by omega)).mp hx; omega)) (inl_reg hq)
      · exact (h.back hx).elim (H.rw_rt hq).2 (H.rw_blocks hq)
      · exact (H.poolByte (h.disp_pool hx)).2.2 (inl_reg hq)
    · obtain ⟨i, hi, rfl, -⟩ := gf_in hx ho
      exact H.stk_blocks (gf_slot H hi) (inl_reg hq)

end

end

#guard_axioms eq_parts
#guard_axioms ro_area
#guard_axioms eq_table_step

end ProverAsm.Bus.X64.BodyKit
