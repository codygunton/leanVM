module

public import ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Reserve
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Hash.Cap
public import ProverX64V3Clmul.Runtime.AllocAbortOf
public import ProverAsm.Runtime.X64.CallRule
import Elf.X64.Sym.Cfg.RtPost
-- The walks' states, whose registers and writes the proofs read.
import all ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Walks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The seeds' `reserve_rehash` in a run `ρ`, x86v3clmul

`seedsReserve_run`: `SeedsReserveFor` for a run that has the C library's contracts (`RunCfg.Ok`), so for a claim's. The leaves are those of
`Seeds.Reserve`; `fallible_with_capacity` is `HashCap.fallible_alloc`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args.Seeds

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Statement.TranscriptTier (InRegions Disjoint stackRegion)
open ProverAsm.Runtime.Hrk (inRange_at)
open ProverX64V3Clmul.Execute.CapFn (NewTab nbN)
open ProverX64V3Clmul.Hash (FalliblePre)
open ProverX64V3Clmul.Execute.ExecuteCellClosure0 (code)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash)

public section

variable [Host] {ρ : RunCfg}

/-- **A walk of the run `ρ`** from `st`, by its leaves: its frame is on the run's stack, its ranges are the run's (`allocWalk`). -/
theorem runWalk (hρ : ρ.Acc) {S F : Nat} {m0 : MachineData} {Ws Rs : List (BitVec 64 × Nat)} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)}
    {cuts : List Nat} {i j : Nat} {sizes ro : List Nat} {regs : List (Reg64 × Sym)} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts i (wst sizes ro regs) = some lv) {st : MachineState} (h0 : StackOk m0 S) (hF : F ≤ S) (hstk : StackAt S m0 st.data)
    (hE : ρ.OnStk S m0) (hWs : ∀ w ∈ Ws, Win S m0 st.data w ∧ ∀ q, InRange w.1 w.2 q → ρ.Rd st.data.dmem q ∧ ρ.Wr st.data.dmem q)
    (hRs : ∀ r ∈ Rs, Win S m0 st.data r ∧ ∀ q, InRange r.1 r.2 q → ρ.Rd st.data.dmem q) (hW2 : Ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (hWR : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2) (hpc : st.pc = Host.addrOf (k + i)) (hj : retsTo j lv = true)
    (hro : ro = List.range' (Ws.length + 1) Rs.length) (hsz : RegionsOk sizes ((fr F m0, F + 8) :: (Ws ++ Rs)))
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (lim : List (Nat × Nat × Nat)) {b : Nat} (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true) (hlo : limOk b (Ws.map (·.2)) lim = true)
    (hbF : b ≤ F + 8) {P : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st1, lf.Holds (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) k st1 → Kept st.data.dmem st1.data.dmem →
      SameOutside st.data.dmem st1.data.dmem (InLim (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) lim) →
      OffWs S m0 Ws st.data.dmem st1.data.dmem → Eventually ρ.tr P st1) : Eventually ρ.tr P st := by
  subst hro
  have hwf : (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).WFRo := wenv_wf h0 hF hstk
    (fun r hr ↦ (List.mem_append.mp hr).elim (fun h ↦ (hWs r h).1) fun h ↦ (hRs r h).1) hW2 hWR
  have hm : Match (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) (wst sizes (List.range' (Ws.length + 1) Rs.length) regs) st.data :=
    match_ofMachine_ro hsz hr trivial trivial trivial
  have hreg : ∀ (r : Nat) (a : BitVec 64) (n : Nat), (wenv F m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).regions[r]? = some (a, n) →
      ∀ i < n, ρ.Rd st.data.dmem (a + BitVec.ofNat 64 i) ∧
        (r ∉ List.range' (Ws.length + 1) Rs.length → ρ.Wr st.data.dmem (a + BitVec.ofNat 64 i)) := by
    intro r a n hr i hi
    have hr' : ((fr F m0, F + 8) :: (Ws ++ Rs))[r]? = some (a, n) := hr
    rcases r with _ | r
    · cases hr'
      have h := hρ.stk st.data.dmem _ (hE _ (frame_scr h0 hF hi))
      exact ⟨h.1, fun _ ↦ h.2⟩
    · rw [List.getElem?_cons_succ] at hr'
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hr'
      rw [List.length_append] at hlt
      by_cases h : r < Ws.length
      · rw [List.getElem?_append_left h] at hr'
        have hw' := hWs _ (List.mem_of_getElem? hr')
        have h' := hw'.2 _ (inRange_at hw'.1.2.2.1 hi)
        exact ⟨h'.1, fun _ ↦ h'.2⟩
      · rw [List.getElem?_append_right (by omega)] at hr'
        have hw' := hRs _ (List.mem_of_getElem? hr')
        exact ⟨hw'.2 _ (inRange_at hw'.1.2.2.1 hi), fun hn ↦ absurd (List.mem_range'_1.mpr ⟨by omega, by omega⟩) hn⟩
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bindR (hρ.run ⟨m, _⟩ _ (run_reachesAcc hp hw hwf (retsTo_ok hj rfl) hm (fun r a n hr i hi ↦ (hreg r a n hr i hi).1)
    fun r a n hr hn i hi ↦ (hreg r a n hr i hi).2 hn)) fun st1 ⟨lf, hlf, h⟩ ↦ ?_
  have hs := h.1.sameOutside_within hwf (List.all_eq_true.mp hlim lf hlf)
  refine cont lf hlf st1 h (h.1.kept_ro hwf) hs fun q h1 h2 ↦ hs q fun hq ↦ ?_
  rcases inLim hlo hq with h3 | ⟨w, hw', h3⟩
  · refine h1 ?_
    have h4 := h0.1
    rw [fr_toNat h0 hF] at h3
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff h0.1 h0.2.1]
    omega
  · exact h2 w hw' ((Sym.inRange_iff (hWs w hw').1.2.2.1).mpr h3)

omit [Host] in
/-- A table's header is data memory. -/
theorem hdr_mapped {d : DataMem} {a ctrl : BitVec 64} {t : RawTable Nat Cell} (h : RawTableAtBy 40 seedEntryAt d a ctrl t) : Mapped d a 32 := fun i hi ↦ by
  obtain ⟨q, j, hq, hj, rfl⟩ : ∃ q j, q < 4 ∧ j < 8 ∧ i = 8 * q + j := ⟨i / 8, i % 8, by omega, by omega, by omega⟩
  rw [← addr_add]
  interval_cases q
  · rw [show a + BitVec.ofNat 64 (8 * 0) = a from BitVec.add_zero _]; exact h.ptr.1 j hj
  · exact h.mask.1 j hj
  · exact h.growth.1 j hj
  · exact h.items.1 j hj

/-- **The post**: the end's facts and the runtime at the return give `TablePost`. -/
theorem post_of {S add : Nat} {σ σ' : RtState} {ctrl p : BitVec 64} {t : RawTable Nat Cell} {mp : Nat → Option Cell} {m m' : MachineData} {n : Nat}
    (he : (⟨ρ.rt, S, 112, σ, m⟩ : Fr).Ok)
    (h : TablePre 40 seedEntryAt foldHash seedsPools (fun m ↦ (reg m .rsi).toNat = add) ρ.rt (S + 112) σ ctrl t mp m) (hm0 : t.mask = 0)
    (hrt : (⟨ρ.rt, S, 112, σ, m⟩ : Fr).RtNow σ' [(p, nbN 40 n)] m') (hlive : σ'.live = (p, nbN 40 n) :: σ.live)
    (hk : (⟨ρ.rt, S, 112, σ, m⟩ : Fr).Keeps m') (hsv : ∀ g, calleeSaved g = true → m'.regs.get64 g = m.regs.get64 g) (hdf : m'.df = false)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ σ.own q ∨ scratch m (S + 112) q ∨ InRange (reg m .rdi) 32 q ∨ (m.dmem.get? q).isNone)
    (hfit : Fit add n) (hT : NewTab m'.dmem (reg m .rdi) p 40 n) :
    TablePost 40 seedEntryAt foldHash add ρ.rt (S + 112) σ ctrl t mp m m' ∧ HoleKept m m' := by
  obtain ⟨⟨e, hn, he2⟩, hcap, -⟩ := hfit
  have hnil : block 40 ctrl t.mask = [] := by rw [block, ite_eq_left hm0]
  have h4 : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he2
  have hn1 : n - 1 + 1 = n := by omega
  let t' : RawTable Nat Cell := { t with mask := n - 1, items := 0, growth := capOf (n - 1), ctrl := fun _ ↦ ctrlEmpty }
  have hbl : block 40 (p + BitVec.ofNat 64 (ctrlOff 40 n)) t'.mask = [(p, nbN 40 n)] := by
    rw [block, ite_eq_right (show ¬ n - 1 = 0 by omega), show t'.mask + 1 = n from hn1, BitVec.add_sub_cancel]
    unfold nbN
    rw [show ctrlOff 40 n + t'.mask + 1 + 16 = ctrlOff 40 n + n + 16 by show ctrlOff 40 n + (n - 1) + 1 + 16 = _; omega]
  have hrg : HashTable.regions 40 (p + BitVec.ofNat 64 (ctrlOff 40 n)) t'.mask = [(p, nbN 40 n)] := by
    rw [HashTable.regions, ite_eq_right (show ¬ n - 1 = 0 by omega), hbl]
  have hin : (p, nbN 40 n) ∈ σ'.live := by rw [hlive]; exact List.mem_cons_self
  have hlm := hrt.at'.2.1.2.2 _ hin
  have htop : p.toNat + nbN 40 n < 2 ^ 64 := hlm.2.2.2.2.2
  have hH := hrt.handed _ (List.mem_singleton_self _)
  have hdisj := h.2.2.2.2.2.2.1
  have hnwA : NoWrap (reg m .rdi) 32 := hdisj.1 _ List.mem_cons_self
  have hnwS := hdisj.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hap := (List.pairwise_cons.mp hdisj.2).1 _ List.mem_cons_self
  have hclA : (⟨ρ.rt, S, 112, σ, m⟩ : Fr).Clean (reg m .rdi) 32 := Fr.clean_of_bytes hnwA fun i hi ↦
    ⟨hdr_mapped h.2.2.1 i hi, h.2.2.2.2.2.2.2.1 _ ⟨_, List.mem_cons_self, inRange_of_lt _ hi⟩, h.hdr_off (inRange_of_lt _ hi)⟩
  have hpos : 0 < nbN 40 n := hlm.2.2.2.2.1
  have hheap := hrt.heapish (List.mem_singleton_self _)
  have hblA : Apart (reg m .rdi) 32 p (nbN 40 n) := by
    have h1 : Apart p (nbN 40 n) (reg m .rdi) 32 := Fr.apart_of_heapish hpos (by decide) hheap hclA
    unfold Apart at h1 ⊢
    omega
  have hblS : Apart (stackRegion m (S + 112)).1 (stackRegion m (S + 112)).2 p (nbN 40 n) :=
    apart_of_bytes (Nat.succ_pos _) hpos fun i hi hr ↦ he.not_scratchRet_of_heapish (hheap i hi) hr
  refine ⟨⟨hdf, σ', p + BitVec.ofNat 64 (ctrlOff 40 n), t', ⟨⟨hsv, fun q hq hs' ↦ hk.getRt (fun h' ↦ hq (.inl h')) hs'⟩, hrt.at'.1, hrt.at'.2.1,
      hs.mono fun q hq ↦ hq.imp_right (.imp_right (.imp_left .inl)), fun q hq ↦ (hrt.own q hq).imp_right .inl, hrt.at'.2.2, hrt.threads⟩,
      fun q hq ↦ (hrt.own q hq).imp_right .inl,
      ⟨hT.ptr, hT.mask, hT.growth, hT.items, ?_, fun j hj ↦ ?_, fun j _ hf ↦ ?_⟩, ?_, hcap, fun b hb ↦ ?_, ?_, .inr ?_,
      fun q ⟨r, hr, hq⟩ hown ↦ ?_, ?_⟩, hrt.hole⟩
  · have := hT.align
    unfold nbN at htop
    rw [toNat_add_ofNat _ _ (by omega)]
    unfold ctrlOff
    omega
  · have hj : j < n - 1 + 16 := hj
    rw [addr_add]
    exact hT.ctrl j (by omega)
  · exact absurd (show ctrlEmpty.toNat < 0x80 from hf) (by decide)
  · rw [map_empty h.2.2.2.1 hm0]
    exact RawTable.rep_fresh (t := t') ⟨e, hn1.trans hn⟩ (.inr (show 3 ≤ n - 1 by omega)) rfl rfl fun _ _ ↦ rfl
  · rw [hbl, List.mem_singleton] at hb
    subst hb
    exact ⟨hin, hlm.1, hlm.2.1⟩
  · rw [hbl, hnil, hlive]
    exact .refl _
  · rw [hbl]
    intro b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact ⟨hH.1, hH.2.1, fun i hi ↦ ⟨(hH.2.2 i hi).1.imp_right (.imp_right False.elim), (hH.2.2 i hi).2⟩⟩
  · rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := inRange_addr hq
    exact Fr.not_own_clean hrt.own hclA hi hown
  · rw [hrg]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hnwA
      · exact hnwS
      · exact hlm.2.1
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true,
        List.Pairwise.nil, and_true]
      exact ⟨⟨hap, hblA⟩, hblS⟩

/-- **The seeds' `reserve_rehash` in the run `ρ`.** -/
theorem seedsReserve_run {k k' S : Nat} (hρ : ρ.Ok) (hp : NativeRustcX64.Placed code k)
    (hc : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal.code k') (hS : ρ.rt.budget + 184 ≤ S) :
    SeedsReserveFor ρ (fun _ ↦ True) ρ.rt S := by
  intro add σ ctrl t mp hm0 hpos hle m ⟨h, hI, _⟩
  obtain ⟨S, rfl⟩ : ∃ S', S = S' + 112 := ⟨S - 112, by omega⟩
  have hf : (⟨ρ.rt, S, 112, σ, m⟩ : Fr).Ok := h.2.1
  have hS' : 112 ≤ S + 112 := by omega
  have hrep := h.2.2.2.1
  have hown0 : ∀ q, InRange (reg m .rdi) 32 q → ¬ σ.own q := fun q hq ↦ h.2.2.2.2.2.2.2.1 _ ⟨_, List.mem_cons_self, hq⟩
  have hnwA : NoWrap (reg m .rdi) 32 := h.2.2.2.2.2.2.1.1 _ List.mem_cons_self
  have hgot := h.2.1.2.2.2.2
  have he : Ent (S + 112) add (InRange (reg m .rdi) 32) m :=
    { stack := h.2.1.1
      df := h.1
      got := fun l hl _ ↦ ⟨(hgot.1.1 l hl).1, (hgot.1.1 l hl).2.1, fun q hq hs ↦ by
        obtain ⟨i, hi, rfl⟩ := inRange_addr hq
        exact hgot.2 l hl i hi hs⟩
      own := fun q hq ↦ ⟨by obtain ⟨i, hi, rfl⟩ := inRange_addr hq; exact hdr_mapped h.2.2.1 i hi, h.hdr_off hq⟩
      noWrap := hnwA
      wr := fun _ h ↦ h
      mask := hm0 ▸ h.2.2.1.mask
      items := (hrep.empty hm0).1 ▸ h.2.2.1.items
      rsi := h.2.2.2.2.2.2.2.2.2
      pos := hpos
      le := hle }
  have hstk : StackAt (S + 112) m m := fun p hp ↦ ProverX64V3Clmul.KeccakGkr.stackOk_mapped he.stack hp
  have winA : ∀ {d : MachineData}, Mapped d.dmem (reg m .rdi) 32 → Win (S + 112) m d (reg m .rdi, 32) := fun hd ↦
    ⟨Nat.succ_pos _, hd, hnwA, fun i hi ↦ h.hdr_off (inRange_of_lt _ hi)⟩
  refine runWalk hρ.acc (st := ⟨m, Kraken.label! seedsRehashLabel⟩) (S := S + 112) (F := 112) (m0 := m) (Ws := []) (Rs := [(reg m .rdi, 32)]) (j := 32) hp w0
    he.stack hS' hstk hI.stk (fun _ h ↦ nomatch h)
    (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact ⟨winA fun i hi ↦ hdr_mapped h.2.2.1 i hi, fun q hq ↦ (hI.hdr _ q hq).1⟩)
    .nil (fun _ h ↦ nomatch h) (hp.label (j := 0) rfl) (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ ⟨?_, (BitVec.add_zero _).symm, trivial⟩
    [(0, 0, 112)] (b := 112) (by decide +kernel) rfl (by decide) fun lf hlf st1 hh hk hs hoff ↦ ?_
  · show rspOf m = _
    exact ((eval_ptr (sz := 120) rfl 112).trans (BitVec.sub_add_cancel _ _)).symm
  have hc0 := call0 he hS' w0 hlf hh hs hk hoff
  have hb1 : rspOf st1.data = rspOf m - BitVec.ofNat 64 112 := hc0.frm.rsp0
  have hk1 : (⟨ρ.rt, S, 112, σ, m⟩ : Fr).Keeps st1.data := hk.toRel
  have hfrm : ∀ {q}, InRange (fr 112 m) (112 + 8) q → ∃ i < 112 + 8, q = fr 112 m + BitVec.ofNat 64 i := fun hq ↦ inRange_addr hq
  have inF : ∀ {b : Nat} {q}, b ≤ 112 + 8 → (fr 112 m).toNat ≤ q.toNat → q.toNat < (fr 112 m).toNat + b → InRange (fr 112 m) (112 + 8) q :=
    fun hb h1 h2 ↦ (Sym.inRange_iff (fr_noWrap he.stack hS')).mpr ⟨h1, by omega⟩
  -- The runtime at the call: only the frame was written.
  have hw1 : ∀ q, InLim (wenv 112 m [] [(reg m .rdi, 32)] m (Host.addrOf (k + 32)).toBitVec) [(0, 0, 112)] q → InRange (fr 112 m) (112 + 8) q := fun q hq ↦
    (inLim (b := 112) (Ws := []) rfl hq).elim (fun h ↦ inF (by decide) h.1 h.2) fun ⟨_, h, _⟩ ↦ nomatch h
  have hrt1 : (⟨ρ.rt, S, 112, σ, m⟩ : Fr).RtNow σ [] st1.data := hf.rtNow.keep hs hk
    (fun q hq ↦ by obtain ⟨i, hi, rfl⟩ := hfrm (hw1 q hq); exact hf.safe_frame (fun _ h ↦ .inl h) hi)
    fun q hq ↦ hstk q (hf.frame_scratch (hw1 q hq))
  have hnwO := out_noWrap he.stack hS'
  have outF : ∀ {q}, InRange (fr 112 m + BitVec.ofNat 64 32) 32 q → ∃ i < 112 + 8, q = fr 112 m + BitVec.ofNat 64 i := fun hq ↦
    let ⟨o, _, h2, e⟩ := out_in hq; ⟨o, by omega, e⟩
  have hrsi := hc0.rsi
  have hrdx := hc0.rdx
  have hsc : ∀ q, InRange (fr 112 m) (112 + 8) q → ∀ {d : DataMem}, ρ.Rd d q ∧ ρ.Wr d q := fun q hq _ ↦ hρ.stk _ q (hI.stk q (hf.frame_scratch hq))
  have scr : ∀ {q}, InRange (fr 112 m + BitVec.ofNat 64 32) 32 q → scratch m (S + 112) q := fun hq ↦ by
    obtain ⟨o, ho1, ho2, rfl⟩ := out_in hq
    refine (ProverX64V3Clmul.KeccakGkr.scratch_iff he.stack.1).mpr ?_
    have h1 := he.stack.1
    rw [fr_off he.stack hS' (by omega)]
    omega
  have hs1 : SameOutside m.dmem st1.data.dmem (CallW σ (S + 112) m (InRange (reg m .rdi) 32)) := hs.mono fun q hq ↦ by
    refine .inr (.inl ((ProverX64V3Clmul.KeccakGkr.scratch_iff he.stack.1).mpr ?_))
    have h1 := he.stack.1
    rcases inLim (b := 112) (Ws := []) rfl hq with h | ⟨_, h, _⟩
    · rw [fr_toNat he.stack hS'] at h
      omega
    · exact nomatch h
  have hpre : FalliblePre ρ.rt S σ st1.data := by
    refine ⟨(by call_rule hc0.frm.fm.df), hf.rtPre_call hrt1 hb1 hk1, ?_, hc0.rdi ▸ hnwO, fun q hq ↦ ?_, fun l hl i hi hq ↦ ?_, by omega⟩
    · rw [hc0.rdi]
      intro i hi
      rw [addr_add]
      exact hc0.frm.stk _ (frame_scr he.stack hS' (by omega))
    · rw [hc0.rdi] at hq
      obtain ⟨o, ho1, ho2, rfl⟩ := out_in hq
      exact ⟨Fr.not_own_clean hrt1.own hf.frame_clean (show o < 112 + 8 by omega), hc0.frm.miss he.stack (by omega) (by omega) (by omega)⟩
    · rw [hc0.rdi] at hq
      obtain ⟨o, ho, e⟩ := outF hq
      exact (hf.safe_frame hrt1.own ho).2 ⟨l, hl, i, hi, e.symm⟩
  have hcall := ProverX64V3Clmul.HashCap.fallible_alloc hc hρ (hρ.malloc _ (Nat.le_refl _)) (hρ.memset _ (Nat.le_refl _)) (S := S) (by omega) σ
    st1.data ⟨⟨⟨hpre, by omega, by omega⟩, fun d q hq ↦ ?_, hI.thaw.call hs1 fun q hq ↦ ?_⟩, fun q hq ↦ hI.stk q (hf.scratch_sub hb1 hq)⟩
  rotate_left
  · rw [hc0.rdi] at hq
    obtain ⟨o, ho, rfl⟩ := outF hq
    exact hsc _ (inRange_of_lt _ ho)
  · rcases hq with h | h | h | h
    · exact .inl h
    · refine .inr (.inl ((ProverX64V3Clmul.KeccakGkr.scratch_iff he.stack.1).mpr ?_))
      have h1 := he.stack.1
      have h2 := fr_toNat he.stack hS'
      have h3 : (rspOf st1.data).toNat = (rspOf m).toNat - 112 := by rw [hb1]; exact h2
      have h4 := (ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)).mp h
      omega
    · rw [hc0.rdi] at h; exact .inr (.inl (scr h))
    · exact (Fr.Keeps.heapish hk1 h).imp id fun h ↦ .inr (.inr h)
  obtain ⟨m1, pc1⟩ := st1
  have hpc1 : pc1 = Kraken.label! fallibleCapLabel := hc0.pc
  subst hpc1
  refine Eventually.bindR hcall fun st2 hr ↦ hr.elim (fun ⟨hpc2, hrsp2, hQ⟩ ↦ ?_) fun h ↦ .done _ (.inr (have a := ProverX64V3Clmul.Runtime.AllocAbort.of_stop h; hρ.stop _ a.1 a.2))
  obtain ⟨hdf2, hh2, σ', c', mask, hpost, hown', hw0, hw8, hw16, hw24, ⟨e, he1⟩, hm3, hcap, hc0', hcal, hctl, hH, hlive⟩ := hQ
  simp only [] at hrsi hrdx
  rw [hrsi] at hH hlive
  rw [hrdx] at hcap
  have hdi1 : reg m1 .rdi = fr 112 m + BitVec.ofNat 64 32 := hc0.rdi
  rw [hdi1] at hpost hw0 hw8 hw16 hw24
  have hrt2 : (⟨ρ.rt, S, 112, σ, m⟩ : Fr).RtNow σ' [(c' - BitVec.ofNat 64 (ctrlOff 40 (mask + 1)), ctrlOff 40 (mask + 1) + mask + 1 + 16)] st2.data :=
    hrt1.alloc_of hf hk1 hpost hown' hH (.of_eq hlive) hh2
  have hsz : ctrlOff 40 (mask + 1) + mask + 1 + 16 = nbN 40 (mask + 1) := by unfold nbN; omega
  rw [hsz] at hrt2 hlive hH
  obtain ⟨nb, hnb⟩ : ∃ nb, nb = c' - BitVec.ofNat 64 (ctrlOff 40 (mask + 1)) := ⟨_, rfl⟩
  rw [← hnb] at hrt2 hlive hH
  have hc' : c' = nb + BitVec.ofNat 64 (ctrlOff 40 (mask + 1)) := by rw [hnb, BitVec.sub_add_cancel]
  have hlm := hrt2.at'.2.1.2.2 _ (hlive ▸ List.mem_cons_self : (nb, nbN 40 (mask + 1)) ∈ σ'.live)
  obtain ⟨-, -, hne, -, -, htop⟩ := hlm
  simp only at hne htop
  have he40 : 40 * (mask + 1) ≤ ctrlOff 40 (mask + 1) := by unfold ctrlOff; omega
  have htop' : nb.toNat + (ctrlOff 40 (mask + 1) + (mask + 1) + 16) < 2 ^ 64 := htop
  have he2 : 2 ≤ e := by
    by_contra h2
    have : e = 0 ∨ e = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have hfit : Fit add (mask + 1) := ⟨⟨e, he1, he2⟩, hcap, by omega⟩
  have hal : nb.toNat % 16 = 0 := by
    rw [hc', toNat_add_ofNat _ _ (by omega)] at hcal
    unfold ctrlOff at hcal
    omega
  have htab : NewTab st2.data.dmem (fr 112 m + BitVec.ofNat 64 32) nb 40 (mask + 1) :=
    ⟨hc' ▸ hw0, hw8, hw16, hw24, hal, fun j hj ↦ by rw [← addr_add, ← hc']; exact hctl j (by omega)⟩
  have hheap := hrt2.heapish (List.mem_singleton_self _)
  have hk2 : (⟨ρ.rt, S, 112, σ, m⟩ : Fr).Keeps st2.data := hk1.trans_rt hpost.keep (fun _ h ↦ h) fun _ h ↦ .inl h
  have hap : ∀ q, ¬ σ.own q → (m.dmem.get? q).isSome → ¬ InRange (fr 112 m + BitVec.ofNat 64 32) 32 q → ¬ scratchRet m1 S q →
      st2.data.dmem.get? q = m1.dmem.get? q := fun q h1 h2 h3 h4 ↦ hpost.2.2.2.1 q fun h5 ↦ by
    rcases h5 with h | h | h | h
    · exact h1 h
    · exact h4 (BarFix.toRet h)
    · exact h3 h
    · have := hk q h2
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)
  have hslot : ∀ q, HeapGot q → ¬ σ.own q ∧ (m.dmem.get? q).isSome ∧ ¬ InRange (reg m .rdi) 32 q := fun q ⟨l, hl, _, hq⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_addr hq
    exact ⟨(hgot.1.1 l hl).2.2 i hi, (hgot.1.1 l hl).1.1 i hi, h.2.2.2.2.2.2.2.2.1 l hl i hi⟩
  have h32 := hc0.after he (S' := S) (st2 := st2) (b := mask + 1) (nb := nb) (by omega) hrsp2 (fun r hr ↦ hpost.1.1 r hr) hdf2
    (fun q hq ↦ hf.mapped_scratchRet hk2 hq)
    (fun q hq h1 h2 ↦ by
      rcases hq with h | h | h' | h | ⟨_, h, _⟩
      · exact h.elim
      · exact hap q (hown0 q h) (he.own q h).1 h1 h2
      · exact hap q (hf.2.2.2.1 q h') (hstk q h') h1 h2
      · exact hap q (hslot q h).1 (hslot q h).2.1 h1 h2
      · exact nomatch h) hfit htab hne htop fun q hq hq' ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_addr hq
      rcases hq' with h' | h' | h' | h' | ⟨_, h', _⟩
      · exact h'.elim
      · exact (hheap i hi).elim (hown0 _ h') fun hu ↦ by
          have := (he.own _ h').1
          rw [Option.isNone_iff_eq_none.mp hu] at this
          exact absurd this (by decide)
      · exact hf.not_scratchRet_of_heapish (hheap i hi) h'
      · exact (hheap i hi).elim (hslot _ h').1 fun hu ↦ by
          have := (hslot _ h').2.1
          rw [Option.isNone_iff_eq_none.mp hu] at this
          exact absurd this (by decide)
      · exact nomatch h'
  have hmA : Mapped st2.data.dmem (reg m .rdi) 32 := fun i hi ↦ by rw [h32.hdr i hi]; exact hdr_mapped h.2.2.1 i hi
  refine runWalk hρ.acc (S := S + 112) (F := 112) (m0 := m) (Ws := [(reg m .rdi, 32)]) (Rs := []) (j := 32) hp w32 he.stack hS' h32.frm.stk hI.stk
    (fun w hw ↦ by rw [List.mem_singleton] at hw; rw [hw]; exact ⟨winA hmA, fun q hq ↦ hI.hdr _ q hq⟩) (fun _ h ↦ nomatch h)
    (List.pairwise_singleton _ _) (fun _ _ _ h ↦ nomatch h) (hpc2.trans hc0.ret) (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩
    ⟨h32.frm.fm.rsp, h32.rbx.trans (BitVec.add_zero _).symm, trivial⟩ [(0, 24, 32), (1, 0, 24)] (b := 32) (by decide +kernel) rfl (by decide)
    fun lf hlf st3 hh hk3 hs3 hoff3 ↦ ?_
  obtain ⟨r1, r2, r3, r4, -, p, n, hpn, hft, hT⟩ := end32 he hS' h32 w32 hlf hh hs3 hk3 hoff3
  obtain ⟨rfl, hnn⟩ : nb = p ∧ nbN 40 (mask + 1) = nbN 40 n := by
    have := List.cons.inj hpn
    exact Prod.mk.inj this.1
  have hw3 : ∀ q, InLim (wenv 112 m [(reg m .rdi, 32)] [] st2.data (Host.addrOf (k + 32)).toBitVec) [(0, 24, 32), (1, 0, 24)] q →
      (InRange (fr 112 m) (112 + 8) q ∧ scratch m (S + 112) q) ∨ InRange (reg m .rdi) 32 q := fun q hq ↦ by
    rcases inLim (b := 32) (Ws := [(reg m .rdi, 32)]) rfl hq with h | ⟨w, h, h'⟩
    · refine .inl ⟨inF (by decide) h.1 h.2, (ProverX64V3Clmul.KeccakGkr.scratch_iff he.stack.1).mpr ?_⟩
      have h1 := he.stack.1
      rw [fr_toNat he.stack hS'] at h
      omega
    · rw [List.mem_singleton] at h
      subst h
      exact .inr ((Sym.inRange_iff hnwA).mpr h')
  have hrt3 := hrt2.keep hs3 hk3 (fun q hq ↦ (hw3 q hq).elim
      (fun h ↦ by obtain ⟨i, hi, rfl⟩ := hfrm h.1; exact hf.safe_frame hrt2.own hi)
      fun h' ↦ ⟨fun ho ↦ (hrt2.own q ho).elim (hown0 q h') fun hu ↦ by
          have := (he.own q h').1
          rw [Option.isNone_iff_eq_none.mp hu] at this
          exact absurd this (by decide),
        fun ⟨l, hl, i, hi, e⟩ ↦ h.2.2.2.2.2.2.2.2.1 l hl i hi (e ▸ h')⟩)
    fun q hq ↦ (hw3 q hq).elim (fun h ↦ h32.frm.stk q (hf.frame_scratch h.1)) fun h ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_addr h; exact hmA i hi
  rw [hnn] at hrt3 hlive
  refine .done _ (.inl ⟨r1, r2, post_of hf h hm0 hrt3 hlive (hk2.trans hk3) r3 r4 (fun q hq ↦ ?_) hft hT⟩)
  refine ((hs3 q fun h ↦ hq ?_).trans (hpost.2.2.2.1 q fun h ↦ hq ?_)).trans (hs1 q hq)
  · exact .inr ((hw3 q h).elim (fun h ↦ .inl h.2) fun h ↦ .inr (.inl h))
  · rcases h with h | h | h | h
    · exact .inl h
    · refine .inr (.inl ((ProverX64V3Clmul.KeccakGkr.scratch_iff he.stack.1).mpr ?_))
      have h1 := he.stack.1
      have h2 := fr_toNat he.stack hS'
      have h3 : (rspOf m1).toNat = (rspOf m).toNat - 112 := by rw [hb1]; exact h2
      have h4 := (ProverX64V3Clmul.KeccakGkr.scratch_iff (m := m1) (S := S) (by omega)).mp h
      omega
    · exact .inr (.inl (scr h))
    · exact (Fr.Keeps.heapish hk1 h).elim .inl fun h ↦ .inr (.inr (.inr h))

#guard_axioms seedsReserve_run

end

end ProverX64V3Clmul.Execute.SegRun.Args.Seeds
