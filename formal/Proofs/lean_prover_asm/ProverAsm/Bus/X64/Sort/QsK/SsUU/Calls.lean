module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Ss

/-!
# `quicksort<(usize, usize)>`'s small sort: the `sort8_stable` calls

From `16` elements the small sort presorts each half's first `8` by `sort8_stable`, `v`'s `8` from `j` into the
scratch's `[a, a + 8)`, the scratch's `[b, b + 8)` its scratch (`call8`): both in the quicksort's frame, above the
callee's stack. A byte of the frame outside what the callee writes is kept (`fr_keep`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ σc : RtState} {xs : List T} {m0 : MachineData}

/-- **A frame byte range above a callee's stack**: the callee entered at the frame's base (`F` below the entry's
RSP) with `S' + F ≤ S` bytes; the `n` bytes at `a`, at least `8` above the base, are off its stack, none of the
runtime's, apart from the GOT slots, mapped, the frame's. -/
theorem fr_reg (hpre : Pre LexLe rt S L σ xs m0) {F S' : Nat} (hF : S' + F ≤ S) {d1 : MachineData}
    (hrt : RtNow 16 rt S σ xs m0 σc d1) (hk : KeptRel (rtRel σ.own) m0.dmem d1.dmem)
        (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    {a : BitVec 64} {n : Nat} (ha : (rspOf m0).toNat + 8 ≤ a.toNat + F) (hn : a.toNat + n ≤ (rspOf m0).toNat) :
    OffStack d1 S' a n ∧ (∀ i < n, ¬σc.own (off a i)) ∧ GotApart a n ∧ Mapped d1.dmem a n ∧
      ∀ i < n, Qs.Fr F m0 (a + BitVec.ofNat 64 i) := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hF0 := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have fr : ∀ i < n, Qs.Fr F m0 (a + BitVec.ofNat 64 i) := fun i hi => by
    unfold Qs.Fr
    rw [inRange_iff (by rw [hF0]; omega), hF0, toNat_add_ofNat _ _ (by omega)]
    omega
  have sb : ∀ i < n, ¬σ.own (a + BitVec.ofNat 64 i) ∧ (m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome := fun i hi =>
    stack_byte hpre (scratch_scratchRet' (fr_scratch hpre (by omega) (fr i hi)))
  refine ⟨⟨by unfold NoWrap; omega, .inr ?_⟩, fun i hi ho => ?_, fun l hl i hi hr => ?_, fun i hi => hk.getRt
      (sb i hi).1 (sb i hi).2,
    fr⟩
  · rw [hrsp, rsp_sub (by rw [hF0]; omega), hF0]
    omega
  · rcases hrt.2.2.2.1 _ ho with h | h
    · exact (sb i hi).1 h
    · have := (sb i hi).2
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · obtain ⟨j, hj, he⟩ := inRange_elim' hr
    exact (got_off hpre l hl i hi).1 (by rw [he]; exact scratch_scratchRet' (fr_scratch hpre (by omega) (fr j hj)))

/-- A part of the slice and a frame byte range are apart. -/
theorem sl_fr_apart (hpre : Pre LexLe rt S L σ xs m0) {F : Nat} (hF : F ≤ S) {b : BitVec 64} {n2 : Nat}
    (h1 : InSl 16 xs m0 b n2) {a : BitVec 64} {n : Nat} (ha : (rspOf m0).toNat ≤ a.toNat + F)
    (hn : a.toNat + n ≤ (rspOf m0).toNat) : Apart b n2 a n ∧ Apart a n b n2 := by
  obtain ⟨o, ho, rfl⟩ := h1
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hend := slice_end hpre.1.1
  obtain ⟨hnw, hap⟩ := (slice_facts hpre.1.1).1
  unfold NoWrap at hnw
  unfold Apart at hap ⊢
  rw [rsp_sub hS0] at hap
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A part of the slice: off a callee's stack (`S' + c ≤ S`), none of the runtime's, apart from the GOT slots. -/
theorem sl_reg (hpre : Pre LexLe rt S L σ xs m0) {c S' : Nat} (hc : S' + c ≤ S) {d1 : MachineData}
    (hrt : RtNow 16 rt S σ xs m0 σc d1) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 c) {b : BitVec 64} {n : Nat}
    (h1 : InSl 16 xs m0 b n) :
    OffStack d1 S' b n ∧ (∀ i < n, ¬σc.own (off b i)) ∧ GotApart b n := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hsl : ∀ i < n, Sl 16 xs m0 (off b i) := fun i hi => by
    obtain ⟨o, ho, rfl⟩ := id h1
    have hend := slice_end hpre.1.1
    unfold Sl
    rw [off, addr_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨?_, fun i hi => hrt.2.2.2.2.2.2.1 _ (hsl i hi), fun l hl i hi hr => ?_⟩
  · obtain ⟨o, ho, rfl⟩ := id h1
    have hend := slice_end hpre.1.1
    obtain ⟨hnw, hap⟩ := (slice_facts hpre.1.1).1
    unfold NoWrap at hnw
    unfold Apart at hap
    rw [rsp_sub hS0] at hap
    refine ⟨by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega, ?_⟩
    unfold Apart
    rw [hrsp, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · obtain ⟨j, hj, he⟩ := inRange_elim' hr
    exact (got_off hpre l hl i hi).2 (by rw [he]; exact hsl j hj)

/-- **A frame byte the callee does not write** is kept. -/
theorem fr_keep (hpre : Pre LexLe rt S L σ xs m0) {F S' : Nat} (hF : S' + F ≤ S) {d1 d2 : MachineData}
    {σc' : RtState} (hrt : RtNow 16 rt S σ xs m0 σc d1) (hk : KeptRel (rtRel σ.own) m0.dmem d1.dmem)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) {G : BitVec 64 → Prop} (hpost : RtPost rt S' σc σc' G d1 d2)
    {a : BitVec 64} (ha : Qs.Fr F m0 a) (hG : ¬G a) : d2.dmem.get? a = d1.dmem.get? a := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hF0 := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have sb := stack_byte hpre (scratch_scratchRet' (fr_scratch hpre (by omega) ha))
  refine hpost.2.2.2.1 a fun h => ?_
  rcases h with h | h | h | h
  · rcases hrt.2.2.2.1 _ h with h | h
    · exact sb.1 h
    · have := sb.2
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · unfold scratch at h
    unfold Qs.Fr at ha
    rw [inRange_iff (by rw [hF0]; omega), hF0] at ha
    rw [hrsp, inRange_iff (by rw [rsp_sub (by rw [hF0]; omega), hF0]; omega), rsp_sub (by rw [hF0]; omega), hF0] at h
    omega
  · exact hG h
  · have := hk.getRt sb.1 sb.2
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

end

/-! ## The scratch's bytes -/

/-- The scratch, from the frame's base. -/
theorem sp_base (m0 : MachineData) : rspOf m0 - BitVec.ofNat 64 uu.F + BitVec.ofInt 64 24 = sp m0 := by
  rw [sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

theorem el_sp_toNat {m0 : MachineData} (hS0 : uu.F ≤ (rspOf m0).toNat) {j : Nat} (hj : 16 * j ≤ 776) :
    (el (sp m0) j).toNat = (rspOf m0).toNat - 824 + 16 * j := by
  rw [toNat_add_ofNat _ _ (by rw [sp_toNat (by simp only [uu] at hS0 ⊢; omega)]; have := (rspOf m0).isLt; omega),
    sp_toNat (by simp only [uu] at hS0 ⊢; omega)]

/-! ## Lists and addresses -/

/-- `L`'s `m` from `j`, `j` elements past `v`. -/
theorem eat_drop_take {d : MachineData} {v : BitVec 64} {L : List T} (h : EAt d v L) {j : Nat} (hj : j ≤ L.length)
    (m : Nat) : EAt d (el v j) ((L.drop j).take m) := by
  rw [← List.take_append_drop j L] at h
  have h2 := (ElemsAt.append.mp h).2
  rw [List.length_take, Nat.min_eq_left hj] at h2
  rw [← List.take_append_drop m (L.drop j)] at h2
  exact (ElemsAt.append.mp h2).1

/-- A pair's words are words. -/
theorem eat_snd {d : MachineData} {v : BitVec 64} {L : List T} (h : EAt d v L) : ∀ x ∈ L, x.2 < 2 ^ 64 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact (h i hi).2.1

/-- Sorted lexicographically, sorted by `keyUU`. -/
theorem sorted_key {d : MachineData} {v : BitVec 64} {L : List T} (h : EAt d v L) (hs : L.Pairwise LexLe) :
    L.Pairwise fun x y => keyUU x ≤ keyUU y :=
  List.Pairwise.imp_of_mem (fun hx hy hl => (lexLe_key (eat_snd h _ hx) (eat_snd h _ hy)).mp hl) hs

/-- An insertion step `8`: the first `8` a sorted permutation `Y`. -/
theorem ins8 {src Y : List T} (h8 : 8 ≤ src.length) (hY : Y.Perm (src.take 8))
    (hs : Y.Pairwise fun x y => keyUU x ≤ keyUU y) : SmallP.Ins keyUU src (Y ++ src.drop 8) 8 := by
  have hl : Y.length = 8 := by rw [hY.length_eq, List.length_take]; omega
  have ht : (Y ++ src.drop 8).take 8 = Y := List.take_left' hl
  exact ⟨by simp only [List.length_append, hl, List.length_drop]; omega, List.drop_left' hl, by rw [ht]; exact hY,
    by rw [ht]; exact hs⟩

/-- `16 h` past `v`, as the code computes it. -/
theorem arg_hS [Kraken.Labels] {E : Env} {n : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 59) :
    (sh4 hS).eval E = BitVec.ofNat 64 (16 * (n / 2)) :=
  ev_sh4 (ev_hS h21 (by omega)) (by omega)

/-- The scratch's `[j]`, from the frame's base. -/
theorem arg_sp (b x : BitVec 64) : BitVec.ofNat 64 16 + (b + BitVec.ofInt 64 8 + x) = b + BitVec.ofInt 64 24 + x := by
  rw [show BitVec.ofInt 64 24 = BitVec.ofInt 64 8 + BitVec.ofNat 64 16 by decide]
  ac_rfl

/-- The scratch's `[n + 8]`, from the frame's base. -/
theorem arg_sp8 (b : BitVec 64) (n : Nat) :
    BitVec.ofNat 64 144 + (b + BitVec.ofInt 64 8 + BitVec.ofNat 64 (16 * n)) =
      b + BitVec.ofInt 64 24 + BitVec.ofNat 64 (16 * (n + 8)) := by
  rw [Nat.mul_add, BitVec.ofNat_add, show BitVec.ofInt 64 24 = BitVec.ofInt 64 8 + BitVec.ofNat 64 16 by decide,
    show BitVec.ofNat 64 144 = BitVec.ofNat 64 16 + BitVec.ofNat 64 (16 * 8) by decide]
  ac_rfl

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ σc : RtState} {xs : List T} {m0 : MachineData}

omit [Host] in
/-- A slice's elements, `o` past its start, kept where the slice's bytes are. -/
theorem eat_keepS {d d' : MachineData} (hk : ∀ p, Sl 16 xs m0 p → d'.dmem.get? p = d.dmem.get? p)
    (hend : (reg m0 .rdi).toNat + 16 * xs.length < 2 ^ 64) {o : Nat} {Ls : List T} (hl : o + Ls.length ≤ xs.length)
    (h : EAt d (off (reg m0 .rdi) (16 * o)) Ls) : EAt d' (off (reg m0 .rdi) (16 * o)) Ls :=
  ElemsAt.of_eq pairAt_local h fun t ht => hk _ (by
    unfold Sl
    rw [off, addr_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega)

/-- The scratch's `8` from `j`, kept where the frame's bytes past the return address and outside two runs of `8`
are. -/
theorem eat_keepF (hpre : Pre LexLe rt S L σ xs m0) (hS : uu.F ≤ S) {d d' : MachineData} {a b : Nat}
    (hk : ∀ p, Qs.Fr uu.F m0 p → (rspOf m0).toNat + 8 ≤ p.toNat + uu.F →
      ¬(InRange (el (sp m0) a) (8 * 16) p ∨ InRange (el (sp m0) b) (8 * 16) p) → d'.dmem.get? p = d.dmem.get? p)
    {j : Nat} (hj : j + 8 ≤ 48) (ha : j + 8 ≤ a ∨ a + 8 ≤ j) (ha' : a ≤ 40) (hb : j + 8 ≤ b ∨ b + 8 ≤ j)
    (hb' : b ≤ 40) {Ls : List T} (hl : Ls.length = 8) (h : EAt d (el (sp m0) j) Ls) : EAt d' (el (sp m0) j) Ls := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hF : uu.F = 848 := rfl
  have tj := el_sp_toNat (m0 := m0) (by omega) (j := j) (by omega)
  have ta := el_sp_toNat (m0 := m0) (by omega) (j := a) (by omega)
  have tb := el_sp_toNat (m0 := m0) (by omega) (j := b) (by omega)
  refine ElemsAt.of_eq pairAt_local h fun t ht => hk _ ?_ ?_ ?_
  · rw [hl] at ht
    unfold Qs.Fr
    rw [inRange_iff (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega), toNat_add_ofNat _ _ (by omega), tj]
    omega
  · rw [hl] at ht
    rw [toNat_add_ofNat _ _ (by omega), tj]
    omega
  · rw [hl] at ht
    rw [inRange_iff (by rw [ta]; omega), inRange_iff (by rw [tb]; omega), ta, tb,
      toNat_add_ofNat (el (sp m0) j) t (by omega), tj]
    omega

end

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ σc : RtState} {xs : List T} {m0 : MachineData}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- What `sort8_stable` writes: its output at RSI and its scratch at RDX. -/
abbrev G8 (d : MachineData) : BitVec 64 → Prop :=
  fun p => InRange (reg d .rsi) (8 * 16) p ∨ InRange (reg d .rdx) (8 * 16) p

/-- **A `sort8_stable` call** from a cut of the whole frame: `v`'s `8` elements `ys` from the slice sorted into the
scratch's `[a, a + 8)`, its `[b, b + 8)` the callee's scratch, both in the frame above the callee's stack. The leaf
writes the return address only. -/
theorem call8 (hs8 : Sort8Spec sort8UULabel rt 40 PairAt 16 LexLe) (hpre : Pre LexLe rt S L σ xs m0)
    (hS : 40 + uu.F ≤ S) {A B : Cut2} (hA : AtK uu k S σ xs m0 A P g st) (hA0 : A.rs = rs0 uu)
    (hAd : A.dirty = frD uu) (hrt : RtNow 16 rt S σ xs m0 σc st.data) (hdf : st.data.df = false)
    (hB : B.rs = rs0 uu) (hBd : B.dirty = frD uu) (hBb : B.bounds = bd0 uu) (hBa : B.aliases = [])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hww : writesWithin Sy [(0, 0, 8)] = true) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call sort8UULabel i)) (hi : B.i = i) {σ' : List (Nat × Sym)}
    (hok : callOk2 σ' [] [] A B 1 Sy (limOf A) clim8 [] = true) {ys : List T} {v : BitVec 64}
    (hys : ys.length = 8) (hv : EAt st.data v ys) (hvs : InSl 16 xs m0 v (8 * 16))
    (hrdi : reg st1.data .rdi = v) {a b : Nat} (hrsi : reg st1.data .rsi = el (sp m0) a)
    (hrdx : reg st1.data .rdx = el (sp m0) b) (hab : a + 8 ≤ b ∨ b + 8 ≤ a) (ha : a ≤ 40) (hb : b ≤ 40)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : ∀ d2 σc' Y, RtNow 16 rt S σ xs m0 σc' d2 → d2.df = false →
      (∀ p, Sl 16 xs m0 p → d2.dmem.get? p = st.data.dmem.get? p) →
      (∀ p, Qs.Fr uu.F m0 p → (rspOf m0).toNat + 8 ≤ p.toNat + uu.F →
        ¬(InRange (el (sp m0) a) (8 * 16) p ∨ InRange (el (sp m0) b) (8 * 16) p) →
        d2.dmem.get? p = st.data.dmem.get? p) →
      EAt d2 (el (sp m0) a) Y → Y.Perm ys → Y.Pairwise LexLe → P' (gC σ' [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', AtK uu k S σ xs m0 B P' g' st2) ∨ AtStop st2) st1 := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hF : uu.F = 848 := rfl
  have hF0 := rsp_sub (x := rspOf m0) (n := uu.F) (by omega)
  have hA0' : A.rs[0]? = some (17, uu.F + 8) := by rw [hA0]; rfl
  have hAd' : ∀ q ∈ A.dirty, q = (0, 0, uu.F) := fun q hq => by rw [hAd] at hq; exact List.mem_singleton.mp hq
  have hlim : limOf A = [(0, 0, uu.F)] := by unfold limOf; rw [hA0]; rfl
  have hl : LimOk 16 uu.F xs m0 A g (limOf A) := fun q hq => by
    rw [hlim, List.mem_singleton] at hq; subst hq; exact .inl ⟨rfl, le_rfl⟩
  set E := A.envAt k g st.data with hE
  have b17 : g 17 = rspOf m0 - BitVec.ofNat 64 uu.F := base_fr hA
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 uu.F, uu.F + 8) := by
    show (A.regions g)[0]? = _; rw [Cut.regions_get, hA0', Option.map_some, b17]
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 uu.F := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨-, hk1, hrtf⟩ := leaf_so hpre (by omega) hA hA0' hAd' hm (ww_of_callOk2 hok) hl
  have hk01 : KeptRel (rtRel σ.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrt1 := hrtf hrt
  -- the slice's bytes, below the frame's base or above the entry's RSP, kept by the leaf
  have hso := hm.sameOutside_within hA.wf hww
  have hv1 : EAt st1.data v ys := by
    refine ElemsAt.of_eq pairAt_local hv fun t ht => hso _ fun ⟨q, hq, b', n', hb', h1, h2⟩ => ?_
    rw [List.mem_singleton] at hq
    subst hq
    rw [h0] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    have := (sl_fr_apart hpre (by omega) hvs (a := rspOf m0 - BitVec.ofNat 64 uu.F) (n := 8) (by rw [hF0]; omega)
      (by rw [hF0]; omega)).1
    obtain ⟨o, ho, he⟩ := hvs
    have hend := slice_end hpre.1.1
    rw [hys] at ht
    unfold Apart at this
    rw [hF0, he, toNat_add_ofNat _ _ (by omega)] at this
    simp only at h1 h2
    rw [hF0, he, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  -- the callee's output and scratch, in the frame
  have tA := el_sp_toNat (m0 := m0) (by omega) (j := a) (by omega)
  have tB := el_sp_toNat (m0 := m0) (by omega) (j := b) (by omega)
  obtain ⟨oA, nA, gA, mA, fA⟩ := fr_reg (S' := 40) hpre (by omega) hrt1 hk01 hrsp1 (a := el (sp m0) a) (n := 8 * 16)
    (by rw [tA]; omega) (by rw [tA]; omega)
  obtain ⟨oB, nB, gB, mB, fB⟩ := fr_reg (S' := 40) hpre (by omega) hrt1 hk01 hrsp1 (a := el (sp m0) b) (n := 8 * 16)
    (by rw [tB]; omega) (by rw [tB]; omega)
  obtain ⟨oV, nV, gV⟩ := sl_reg (S' := 40) hpre (by omega) hrt1 hrsp1 hvs
  have apAV := sl_fr_apart hpre (by omega) hvs (a := el (sp m0) a) (n := 8 * 16) (by rw [tA]; omega) (by rw [tA]; omega)
  have apBV := sl_fr_apart hpre (by omega) hvs (a := el (sp m0) b) (n := 8 * 16) (by rw [tB]; omega) (by rw [tB]; omega)
  have apAB : Apart (el (sp m0) a) (8 * 16) (el (sp m0) b) (8 * 16) := by unfold Apart; rw [tA, tB]; omega
  have hPc : Sort8Pre rt 40 σc PairAt 16 ys st1.data := by
    refine ⟨hrt1.rtPre hpre hk01 hrsp1 (by omega), hys, by rw [hrdi]; exact hv1, by rw [hrsi]; exact mA,
      by rw [hrdx]; exact mB, ⟨fun r hr => ?_, ?_⟩, (Coarsen.df_leaf hm).trans hdf⟩
    · rw [hrsi, hrdx, hrdi] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [⟨oA, nA, gA⟩, ⟨oB, nB, gB⟩, ⟨oV, nV, gV⟩]
    · rw [hrsi, hrdx, hrdi]
      refine .cons (fun r hr => ?_) (.cons (fun r hr => ?_) (List.pairwise_singleton _ _))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [apAB, apAV.2]
      · rw [List.mem_singleton] at hr
        subst hr
        exact apBV.2
  -- the bytes it writes: the frame's, past the return address and below `800`
  have hGfr : ∀ p, G8 st1.data p → ∃ j < 8 * 16, ∃ base, (base = el (sp m0) a ∨ base = el (sp m0) b) ∧
      p = base + BitVec.ofNat 64 j := fun p hp => by
    rcases hp with hp | hp
    · rw [hrsi] at hp; obtain ⟨j, hj, rfl⟩ := inRange_elim' hp; exact ⟨j, hj, _, .inl rfl, rfl⟩
    · rw [hrdx] at hp; obtain ⟨j, hj, rfl⟩ := inRange_elim' hp; exact ⟨j, hj, _, .inr rfl, rfl⟩
  have hbB : ∀ env : Env, env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 uu.F, uu.F + 8) →
      ∀ q ∈ B.bounds, (q.1.eval env).toNat < q.2 := fun env h0' => by
    rw [hBb]
    exact bd0_ok h0' (by rw [hF0]; have := frameOk_uu.align; have := pre_align hpre.1.1; simp only [uu] at *; omega)
      (by rw [hF0]; omega) frameOk_uu.copy
  refine call_at (B := B) (P' := P') hpre (by omega) (S' := 40) (by omega) hA hA0' hAd'
    (fun r hr b' n hb => by
      rw [Cut.regions_get, hA0] at hb
      match r, hr, hb with | r + 1, _, hb => cases hb)
    hrt (by rw [hB]; rfl) (by rw [hBd]; rfl) hbB hBa hm hrsp1 hpc (hs8 σc ys) hPc hi hok hl (G := G8 st1.data)
    (fun p hp => .inr ?_) (fun r b' n hb hr j hj hG => ?_) (fun p hp => .inr ?_) (fun d2 hq => ?_)
    (fun d2 σc' hq hrt2 hpost hdf2 => ?_)
  · obtain ⟨j, hj, base, hb', rfl⟩ := hGfr p hp
    rcases hb' with rfl | rfl
    exacts [fA j hj, fB j hj]
  · -- the frame's bytes it writes are in `clim8`
    have hb0 : r = 0 := by
      rw [Cut.regions_get, hA0] at hb
      match r, hb with | 0, _ => rfl | r + 1, hb => cases hb
    subst hb0
    rw [Cut.regions_get, hA0', Option.map_some, Option.some.injEq, Prod.mk.injEq, b17] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨j', hj', base, hb', he⟩ := hGfr _ hG
    refine ⟨(0, 24, 800), List.mem_singleton_self _, _, _, h0, ?_, ?_⟩ <;> simp only <;>
      rw [he, toNat_add_ofNat _ _ (by rcases hb' with rfl | rfl <;> omega), hF0] <;>
      rcases hb' with rfl | rfl <;> omega
  · -- `clim8` in the frame
    obtain ⟨q, hq, b', n', hb', h1, h2⟩ := hp
    rw [clim8, List.mem_singleton] at hq
    subst hq
    rw [h0] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    simp only at h1 h2
    unfold Qs.Fr
    rw [inRange_iff (by rw [hF0]; omega), hF0]
    rw [hF0] at h1 h2
    omega
  · obtain ⟨Y, hpost, -, -, -, hdf2⟩ := hq
    refine ⟨σc, hpost, rfl, fun p hp => ?_, hdf2⟩
    obtain ⟨j, hj, base, hb', rfl⟩ := hGfr p hp
    rcases hb' with rfl | rfl
    exacts [nA j hj, nB j hj]
  · obtain ⟨Y, -, hY, hp, hs, -⟩ := hq
    -- a byte outside the leaf's return address
    have hout : ∀ p, ((rspOf m0).toNat + 8 ≤ p.toNat + uu.F ∨ p.toNat + uu.F < (rspOf m0).toNat) →
        st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp => hso _ fun ⟨q, hq, b', n', hb', h1, h2⟩ => by
      rw [List.mem_singleton] at hq
      subst hq
      rw [h0] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      simp only at h1 h2
      rw [hF0] at h1 h2
      omega
    refine hP' d2 σc' Y hrt2 hdf2 (fun p hp => ?_) (fun p hp hp8 hG => ?_) (by rw [← hrsi]; exact hY) hp hs
    · obtain ⟨-, -, hsr⟩ := sl_byte hpre hp
      have hnG : ¬G8 st1.data p := fun hG => by
        obtain ⟨j, hj, base, hb', rfl⟩ := hGfr p hG
        rcases hb' with rfl | rfl
        exacts [hsr (scratch_scratchRet' (fr_scratch hpre (by omega) (fA j hj))),
          hsr (scratch_scratchRet' (fr_scratch hpre (by omega) (fB j hj)))]
      rw [hrt1.keep hpre hrsp1 (S' := 40) (by omega) hk01 hpost hp hnG]
      refine hout p ?_
      obtain ⟨t, ht, rfl⟩ := sl_elim hp
      have hend := slice_end hpre.1.1
      obtain ⟨hnw, hap⟩ := (slice_facts hpre.1.1).1
      unfold Apart at hap
      rw [rsp_sub hS0] at hap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [fr_keep hpre (S' := 40) (by omega) hrt1 hk01 hrsp1 hpost hp (fun h => hG (by rw [← hrsi, ← hrdx]; exact h))]
      exact hout p (.inl hp8)

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
