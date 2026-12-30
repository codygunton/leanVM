module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Facts
import ProverAsm.Heavy

/-!
# `Plan::new::{closure#0}` (x86-64): a call of `next`

- `next_pre`: `next`'s entry at its call. `next_post`: what the closure knows at its return.
- `go_next`: the call, three segment ends, to the cut after it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverX64V3Clmul.Shim (emptyTableLabel emptyGroupLabel)
open ProverX64V3Clmul.Execute.ExecutePlanClosure0 (code jumpTargets)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next (gOf_lt inRange_sub word_agree nameIn_agree load_word load_wordAt' toNat_of_ofNat
  wordAt_of_bytes bytes_of_wordAt iterAt_agree word_write eval_not eval_cmpEq eval_isZero edgeOk2_within callOk2_within)

@[expose] public section

/-- **The closure's walk** from `st`, which holds the blocks `cur`, with `n` segment ends left. -/
abbrev GO [Host] (rt : Runtime) (tb : BitVec 64) (stop : MachineState → Prop) (c : CC) (n : Nat) (cur : List Region) (st : MachineState) :
    Prop :=
  AllocGo rt (c.S + frameSize) tb c.R c.W c.m0 (fun _ _ ↦ True) stop
    (fun cs' st ↦ st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = c.m0.regs.get64 g) ∧ ClosPost c.toClosArgs c.m0 cs' st.data) n cur st

/-- What `next` writes in the closure's frame, the iterator at `o`. -/
def NextW (c : CC) (o : Nat) (q : BitVec 64) : Prop := InRegions (nextObjs (c.base + BitVec.ofNat 64 o) (hdr c)) q

/-- The arguments of the call of `next`. -/
def nextArgs (c : CC) (h : NumHeap) (names : List (String × Nat)) (pr : Bool) (p : IterPos) : NextArgs where
  N := c.N
  e := c.e
  ls := c.ls
  hp := c.hp
  a := hdr c
  p := p
  h := h
  names := names
  printing := pr

end

public section

section
variable [Kraken.Labels] {c : CC} {cur : List Region} {g : Nat → BitVec 64} {t : Nat} {hs : Nat → PartHdr} {own rest : List Region}
  {d1 : MachineData} {h : NumHeap} {names : List (String × Nat)} {ids : List Nat} {pr : Bool} {p : IterPos} {o : Nat}

/-- **The lists in a memory** that agrees on what the closure reads. -/
theorem lists_agree (he : c.Entry) {d : DataMem} (hd : ∀ q, c.R q → d.get? q = c.m0.dmem.get? q) : ListsAt d c.e c.ls c.hp := by
  obtain ⟨h1, h2, h3, h4⟩ := he.lists
  refine ⟨h1, h2, h3, fun i hi ↦ ?_⟩
  obtain ⟨w0, hne, w8, hnw, hh⟩ := h4 i hi
  obtain ⟨r1, r2⟩ := he.hints i hi
  have hl : ∀ {o n v : Nat}, o + n ≤ 32 → WordAt c.m0.dmem (listAddr c.e i + BitVec.ofNat 64 o) n v → WordAt d (listAddr c.e i + BitVec.ofNat 64 o) n v :=
    fun ho hw ↦ word_agree hw fun q hq ↦ hd q (by
      obtain ⟨j, hj, rfl⟩ := at_off (inRange_sub hq ho (by decide))
      exact r2 j hj)
  refine ⟨?_, hne, hl (o := 8) (by decide) w8, hnw, fun j hj ↦ ?_⟩
  · have := hl (o := 0) (n := 8) (by decide) (by rw [BitVec.add_zero]; exact w0)
    rwa [BitVec.add_zero] at this
  obtain ⟨w4, hnm⟩ := hh j hj
  have hb : ∀ {o n : Nat}, o + n ≤ 40 → ∀ q, InRange (c.hp i + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) n q →
      d.get? q = c.m0.dmem.get? q := fun {o n} ho q hq ↦ hd q (by
    rw [addr_add] at hq
    unfold NoWrap at hnw
    obtain ⟨j', hj', rfl⟩ := at_off (inRange_sub (N := 40 * c.ls[i].1.length) hq (by omega) (by omega))
    exact r1 j' hj')
  refine ⟨?_, fun s hs ↦ ?_⟩
  · have := word_agree (a := c.hp i + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 0) (by rw [BitVec.add_zero]; exact w4) (hb (o := 0) (by decide))
    rwa [BitVec.add_zero] at this
  · obtain ⟨q, n1, n2, n3, n4⟩ := hnm s hs
    refine ⟨q, word_agree n1 (hb (o := 24) (by decide)), ?_, fun l hl' ↦ ?_, n4⟩
    · have e : c.hp i + BitVec.ofNat 64 (40 * j) + 24#64 + 8#64 = c.hp i + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 32 :=
        addr_add (c.hp i + BitVec.ofNat 64 (40 * j)) 24 8
      rw [e] at n2 ⊢
      exact word_agree n2 (hb (o := 32) (by decide))
    · rw [hd]
      · exact n3 l hl'
      · refine he.names _ ⟨i, hi, j, hj, q.toNat, s.utf8ByteSize, n1, ?_, by rw [hs]; rfl, ?_⟩
        · have e : c.hp i + BitVec.ofNat 64 (40 * j) + 24#64 + 8#64 = c.hp i + BitVec.ofNat 64 (40 * j) + 32#64 :=
            addr_add (c.hp i + BitVec.ofNat 64 (40 * j)) 24 8
          rw [e] at n2
          exact n2
        · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
          exact inRange_base_add (by rwa [ProverAsm.Model.Shim.length_toUTF8_toList] at hl')

/-- **A hint's name's bytes** are the hints' names', by the name's pointer in a memory that agrees. -/
theorem name_rd (he : c.Entry) {d : DataMem} (hd : ∀ q, c.R q → d.get? q = c.m0.dmem.get? q) (i : Nat) (hi : i < c.ls.length) (j : Nat)
    (hj : j < c.ls[i].1.length) (s : String) (hs : c.ls[i].1[j].streamName = some s) (q : BitVec 64)
    (hq : WordAt d (c.hp i + BitVec.ofNat 64 (40 * j) + 24#64) 8 q.toNat) : ReadsIn c.N q s.utf8ByteSize := fun l hl ↦ by
  obtain ⟨-, -, -, hnw, hh⟩ := he.lists.2.2.2 i hi
  obtain ⟨q', n1, n2, -, -⟩ := (hh j hj).2 s hs
  have hq0 : WordAt c.m0.dmem (c.hp i + BitVec.ofNat 64 (40 * j) + 24#64) 8 q.toNat := by
    unfold NoWrap at hnw
    refine word_agree hq fun a ha ↦ (hd a ?_).symm
    rw [show c.hp i + BitVec.ofNat 64 (40 * j) + 24#64 = c.hp i + BitVec.ofNat 64 (40 * j + 24) from addr_add _ _ _] at ha
    obtain ⟨j', hj', rfl⟩ := at_off (inRange_sub (N := 40 * c.ls[i].1.length) ha (by omega) (by omega))
    exact (he.hints i hi).1 j' hj'
  obtain rfl := Next.word_inj hq0 n1
  refine ⟨i, hi, j, hj, q.toNat, s.utf8ByteSize, n1, ?_, by rw [hs]; rfl, ?_⟩
  · have e : c.hp i + BitVec.ofNat 64 (40 * j) + 24#64 + 8#64 = c.hp i + BitVec.ofNat 64 (40 * j) + 32#64 :=
      addr_add (c.hp i + BitVec.ofNat 64 (40 * j)) 24 8
    rw [e] at n2
    exact n2
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact inRange_base_add hl

/-- **`next`'s objects in the frame**: none wraps around, no two have a common byte, all above the return slot. -/
theorem objs_ok (he : c.Entry) (ho : o = 96 ∨ o = 200) : Disjoint (nextObjs (c.base + BitVec.ofNat 64 o) (hdr c)) ∧ c.x.Lent (NextW c o) := by
  obtain ⟨n1, n2, n3, -⟩ := frame_num he
  have e := fun {a : Nat} (h : a < 328) ↦ frame_toNat he h
  constructor
  · refine ⟨fun r hr ↦ ?_, ?_⟩
    · simp only [nextObjs, hdr, List.mem_cons, List.not_mem_nil, or_false] at hr
      unfold NoWrap
      rcases hr with rfl | rfl | rfl | rfl <;> simp only <;> rw [e (by omega)] <;> omega
    · simp only [nextObjs, hdr, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Apart]
      rw [e (a := o) (by omega), e (a := 168) (by omega), e (a := 48) (by omega), e (a := 15) (by omega)]
      refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, fun _ h ↦ h.elim, List.Pairwise.nil⟩
  · rintro q ⟨r, hr, hq⟩
    simp only [nextObjs, hdr, List.mem_cons, List.not_mem_nil, or_false] at hr
    have go : ∀ {a n : Nat}, 8 ≤ a → a + n ≤ 328 → InRange (c.base + BitVec.ofNat 64 a) n q →
        ∃ i, 8 ≤ i ∧ i < c.x.F + 8 ∧ q = c.x.base + BitVec.ofNat 64 i := fun {a n} h8 hn hq ↦ by
      obtain ⟨i, hi, rfl⟩ := at_off hq
      exact ⟨a + i, by omega, (by omega : a + i < 320 + 8), addr_add c.base a i⟩
    rcases hr with rfl | rfl | rfl | rfl
    · exact .inr (go (by omega) (by omega) hq)
    · exact .inr (go (by omega) (by omega) hq)
    · exact .inr (go (by omega) (by omega) hq)
    · exact .inr (go (by omega) (by omega) hq)

/-- **`next`'s entry at its call.** -/
theorem next_pre (he : c.Entry) (hC : Cm c cur g d1 t hs own) (hN : NumS c d1.dmem o h names pr p) (hP : Prog c t p names ids pr)
    (ho : o = 96 ∨ o = 200) (hfn : FnPre c.S c.R (NextW c o) h.blocks d1) (hp : cur.Perm (h.blocks ++ rest))
    (hdi : reg d1 .rdi = c.base + BitVec.ofNat 64 o) : NextPre c.S (nextArgs c h names pr p) c.R (NextW c o) h.blocks d1 := by
  obtain ⟨hb1, hb2⟩ := hP.inv he
  have hn := hb2.names
  have hR : ∀ q, c.R q → d1.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦ hC.ro q (.inl hq)
  obtain ⟨hob, -⟩ := objs_ok he ho
  have hpool : ∀ b ∈ HashTable.poolRegions nextPools, b ∈ planConstRegions := fun b hb ↦ by
    simp only [HashTable.poolRegions, nextPools, strPools, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp [planConstRegions]
  refine ⟨hfn, hdi ▸ hN.iter, lists_agree he hR, hN.num, ?_, fun x hx ↦ ?_, rfl, (List.pairwise_append.mp (hC.held.perm hp).apart).1, hdi ▸ hob,
    fun b hb q hq ↦ ⟨b, hdi ▸ hb, hq⟩, fun q hq ↦ ?_, fun b hb ↦ he.constsR b (hpool b hb), fun h0 ↦ ?_, he.names, name_rd he hR,
    he.hints⟩
  · show names.length + (p.rem c.ls).length < 2 ^ 32
    simp only at hn
    omega
  · have := hb2.pops x hx
    show x.2 + (p.rem c.ls).length < 2 ^ 64
    omega
  · obtain ⟨p1, p2⟩ := he.consts.2.2.2.2 q hq
    refine ⟨fun i hi ↦ ?_, p2⟩
    have hb := (he.constsR _ (hpool _ (List.mem_map_of_mem hq))).2
    rw [hR _ (hb _ (inRange_base_add hi))]
    exact p1 i hi
  · have h1 := hN.empty h0
    have h2 := he.constsR (grpAddr, 16) (by simp [planConstRegions])
    exact h1 ▸ h2

end

section
variable [Host] {c : CC} {k : Nat} {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop} {cur : List Region} {g : Nat → BitVec 64}
  {st st' : MachineState} {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {t : Nat} {hs : Nat → PartHdr} {extra : List Region}
  {h : NumHeap} {names : List (String × Nat)} {ids : List Nat} {pr : Bool} {p : IterPos} {o : Nat}

omit [Host] in
/-- A ghost that the call does not give. -/
theorem gC_other [Kraken.Labels] {E : Env} {d : MachineData} {j : Nat} (h34 : j ≠ 34) (h35 : j ≠ 35) :
    gC [] [(.rax, 34), (.rdx, 35)] [] E d j = E.vars j := by
  have h : List.find? (fun q : Reg64 × Nat ↦ q.2 == j) [(.rax, 34), (.rdx, 35)] = none := by
    rw [List.find?_eq_none]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only [beq_iff_eq] <;> omega
  simp [gC, sv, List.lookup]
  rw [h]
  rfl

/-- **The call of `next`**, at `st'`, to the cut `B` after it, with the facts `P'`. -/
theorem go_next (he : c.Entry) (hNx : NextFn rt c.S tb stop) (hA : c.x.At k cur A P g st) (hrsA : A.rs = baseRs)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Kraken.label! nextLabel)
    (hret : retOf st'.data = Host.addrOf (k + B.i)) {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [(.rax, 34), (.rdx, 35)] [] A B 6 S lim ((0, 0, 8) :: clim) [] = true) (hbg : BaseG c g)
    (hC : Cm c cur g st'.data t hs (h.blocks ++ extra)) (hN : NumS c st'.data.dmem o h names pr p) (hPr : Prog c t p names ids pr)
    (ho : o = 96 ∨ o = 200) (hsp : rspOf st'.data = c.base) (hdi : reg st'.data .rdi = c.base + BitVec.ofNat 64 o)
    (hcl : ∀ a n, (a, n) ∈ [(15, 1), (48, 24), (168, 32), (o, 72)] → ∃ l ∈ clim, l.1 = 0 ∧ l.2.1 ≤ a ∧ a + n ≤ l.2.2)
    (hrs : B.rs = baseRs) (hro : ∀ r < 6, r ∈ B.ro ↔ r ∈ baseRo) (hbd : B.bounds = baseBounds) (hal : B.aliases = [])
    {P' : List Region → (Nat → BitVec 64) → MachineData → Prop}
    (hP' : ∀ cur' g' (st2 : MachineState) h' names' pr' p', (∀ j, j ≠ 34 → j ≠ 35 → g' j = g j) → Cm c cur' g' st2.data t hs (h'.blocks ++ extra) →
      NumS c st2.data.dmem o h' names' pr' p' → Res c g' t p' names' ids pr' → (p.rem c.ls).length = (p'.rem c.ls).length + (if (g' 34).setWidth 32 = 0#32 then 0 else 1) →
      (∀ q, InWords extra q → st2.data.dmem.get? q = st'.data.dmem.get? q) → P' cur' g' st2.data) {n : Nat}
    (ih : ∀ cur' g' st2, c.x.At k cur' B (P' cur') g' st2 → GO rt tb stop c n cur' st2) : GO rt tb stop c (n + 3) cur st' := by
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.at2.wf
  have hp : cur.Perm (h.blocks ++ (extra ++ prevBlocks hs c.start t)) := by rw [← List.append_assoc]; exact hC.perm
  obtain ⟨hob, hLent⟩ := objs_ok he ho
  have hheld := hC.held.perm hp
  obtain ⟨hfn, hin⟩ := hA.pre (CC.ok he) (show 0 < frameSize by decide) (show frameSize % 16 = 0 by decide) he.gotStack hk1 hheld
    (fun q hq ↦ hC.ro q (.inr hq)) hsp hC.df hLent
  have hpre := next_pre he hC hN hPr ho hfn hp hdi
  have hgo := (hNx (nextArgs c h names pr p)).call (S := c.S + frameSize) (R := c.R) (W := c.W) (m := c.m0) (rest := extra ++ prevBlocks hs c.start t)
    (k₂ := n) hpc hpre hin hheld.off fun cs' st2 q1 q2 q3 hpost hf ↦
      ih (cs' ++ (extra ++ prevBlocks hs c.start t)) (gC [] [(.rax, 34), (.rdx, 35)] [] (A.envAt k g st.data) st2.data) st2 ?_
  · exact AllocGo.mono (fun _ _ h ↦ h) (fun _ _ ⟨_, hp, h1, h2, h3, h4, hs, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, hs, hp.symm.trans h5,
      fun b hb ↦ h6 b (hp.mem_iff.mpr hb), (hp.pairwise_iff fun h ↦ h.symm).mp h7, h8⟩) _ _ _ (AllocGo.perm _ _ _ _ hp.symm hgo)
  obtain ⟨hdf, p', h', hph, hbl, hpw, h0, hit, hrem, hres⟩ := hpost
  obtain ⟨f1, f2, f3, f4, f5⟩ := hheld.after (CC.ok he) hsp hin.stack hLent hf hbl hpw
  rw [hdi] at hit
  have hgj : ∀ j, j ≠ 34 → j ≠ 35 → gC [] [(.rax, 34), (.rdx, 35)] [] (A.envAt k g st.data) st2.data j = g j := fun j h34 h35 ↦ gC_other h34 h35
  have hbg2 : BaseG c (gC [] [(.rax, 34), (.rdx, 35)] [] (A.envAt k g st.data) st2.data) :=
    hbg.keep fun j hj ↦ hgj j (by omega) (by omega)
  have g34 : gC [] [(.rax, 34), (.rdx, 35)] [] (A.envAt k g st.data) st2.data 34 = reg st2.data .rax := rfl
  have g35 : gC [] [(.rax, 34), (.rdx, 35)] [] (A.envAt k g st.data) st2.data 35 = reg st2.data .rdx := rfl
  have hslots : ∀ t', c.start ≤ t' → t' < t → ∀ q, InRange (c.e.slot t') 56 q → st2.data.dmem.get? q = st'.data.dmem.get? q := fun t' a b q hq ↦ by
    have hw := (slot_num he a (Nat.lt_trans b hC.hi)).2.2 q hq
    refine f3 q hw fun hn ↦ ?_
    obtain ⟨i, h8, hi, rfl⟩ := (hLent q hn).resolve_left fun _ ↦ off_frame he hC.held (.inr (.inl hw)) (by
      obtain ⟨r, hr, hq'⟩ := hn
      have go : ∀ a n, a + n ≤ 328 → InRange (c.base + BitVec.ofNat 64 a) n q → InRange c.base (frameSize + 8) q :=
        fun _ _ h hq ↦ inRange_sub hq h (by decide)
      simp only [nextObjs, hdr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact go _ 72 (by omega) hq'
      · exact go _ 32 (by omega) hq'
      · exact go _ 24 (by omega) hq'
      · exact go _ 1 (by omega) hq')
    exact off_frame he hC.held (.inr (.inl hw)) (inRange_base_add hi)
  have hC2 : Cm c (cs' ++ (extra ++ prevBlocks hs c.start t)) (gC [] [(.rax, 34), (.rdx, 35)] [] (A.envAt k g st.data) st2.data) st2.data t hs
      (h'.blocks ++ extra) :=
    ⟨hdf, hbg2, (hgj 22 (by decide) (by decide)).trans hC.g22, (hgj 32 (by decide) (by decide)).trans hC.g32,
      (hgj 33 (by decide) (by decide)).trans hC.g33, hC.lo, hC.hi, by rw [List.append_assoc]; exact hph.append_right _, f1,
      fun q hq ↦ (f2 q hq).trans (hC.ro q hq), fun t' a b ↦ PartIn.agree (hC.parts t' a b)
        (fun b' hb' ↦ (hC.held.own b' (hC.perm.mem_iff.mpr (List.mem_append_right _ (mem_prevBlocks.mpr ⟨t', a, b, hb'⟩)))).2.1) (hslots t' a b)
        (fun q hq ↦ f2 q (.inl (he.names q hq))) fun q ⟨b', hb', hq⟩ ↦ f5 q (InWords.right ⟨b', mem_prevBlocks.mpr ⟨t', a, b, hb'⟩, hq⟩)⟩
  have hempty : h'.t.mask = 0 → h'.ctrl = grpAddr := fun hz ↦ by
    obtain ⟨e1, e2⟩ := h0 hz
    exact e1.trans (hN.empty e2)
  have key : ∃ names' pr', NumS c st2.data.dmem o h' names' pr' p' ∧
      Res c (gC [] [(.rax, 34), (.rdx, 35)] [] (A.envAt k g st.data) st2.data) t p' names' ids pr' ∧ (p.rem c.ls).length = (p'.rem c.ls).length +
        (if (gC [] [(.rax, 34), (.rdx, 35)] [] (A.envAt k g st.data) st2.data 34).setWidth 32 = 0#32 then 0 else 1) := by
    rw [g34]
    unfold Res
    rw [g34, g35]
    replace hrem : p'.rem c.ls = (p.rem c.ls).tail := hrem
    rcases hr : p.rem c.ls with _ | ⟨x, l⟩
    · have hres : (reg st2.data .rax).setWidth 32 = 0#32 ∧ NumAt c.N st2.data.dmem (hdr c) h' names pr := by
        have hr' : (nextArgs c h names pr p).rem = [] := hr
        rw [hr'] at hres
        exact hres
      rw [hr, List.tail_nil] at hrem
      obtain ⟨dn, d1, d2⟩ := hPr
      exact ⟨names, pr, ⟨hres.2, hempty, hit⟩, .inl ⟨hres.1, hrem, dn, by rw [hrem]; rw [hr] at d1; exact d1, d2⟩, by rw [hrem, hres.1]; rfl⟩
    · have hres : (reg st2.data .rax).setWidth 32 = 1#32 ∧ (reg st2.data .rdx).setWidth 32 = BitVec.ofNat 32 (numberOne names pr x).2 ∧
          NumAt c.N st2.data.dmem (hdr c) h' (numberOne names pr x).1.1 (numberOne names pr x).1.2 := by
        have hr' : (nextArgs c h names pr p).rem = x :: l := hr
        rw [hr'] at hres
        exact hres
      rw [hr, List.tail_cons] at hrem
      refine ⟨_, _, ⟨hres.2.2, hempty, hit⟩, .inr ⟨hres.1, _, hres.2.1, hPr.next hr hrem⟩, ?_⟩
      rw [hrem, hres.1]
      rfl
  obtain ⟨names', pr', hN2, hR2, hl⟩ := key
  refine hA.call (cur := cur) (CC.ok he) hm rfl hok (q1.trans hret) hsp q2 q3 hf (fun q hq ↦ ?_) hrsA hbg.base hrs hro hbg2.base
    (fun q hq ↦ by rw [hal] at hq; cases hq) (fun q hq ↦ by
      rw [hbd] at hq
      exact align_ok he (base_at (B := B) (more := []) (by rw [hrs, List.append_nil]) hbg2 k _ (r := 0) (by decide) rfl) q hq)
    (hP' _ _ st2 h' names' pr' p' hgj hC2 hN2 hR2 hl fun q hq ↦ f5 q (InWords.left hq))
  -- what `next` writes is in the cut's ranges
  obtain ⟨r, hr, hq⟩ := hq
  have h0' := base_at (B := A) (more := []) (by rw [hrsA, List.append_nil]) hbg k st.data (r := 0) (by decide) rfl
  have go : ∀ a n, (a, n) ∈ [(15, 1), (48, 24), (168, 32), (o, 72)] → InRange (c.base + BitVec.ofNat 64 a) n q →
      InLim (A.envAt k g st.data) clim q := fun a n hmem hq ↦ by
    obtain ⟨l, hl, e1, e2, e3⟩ := hcl a n hmem
    have ha : 0 < n ∧ a + n ≤ 328 := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    obtain ⟨n1, n2, n3, -⟩ := frame_num he
    have e := frame_toNat he (o := a) (by omega)
    rw [inRange_iff (by omega), e] at hq
    exact ⟨l, hl, c.base, frameSize + 8, by rw [e1]; exact h0', by omega, by omega⟩
  simp only [nextObjs, hdr, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact go o 72 (by simp) hq
  · exact go 168 32 (by simp) hq
  · exact go 48 24 (by simp) hq
  · exact go 15 1 (by simp) hq

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
