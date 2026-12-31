module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepF

/-!
# A level of the climb: a full parent's split, the copies into the new node

`qf_call`: from a cut with `QF` (regions `11` the parent `P`, `12` the right half, `13` the new node
`N`), a walk storing `ws` in `P` or `N`, then `memcpy(N + od, P + os, len)`, returns to a cut with
`QF` of the maps composed.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

/-- `P`'s map after the walk's stores (`w13`: the stores in `N`). -/
def fPw (w13 : Bool) (fP : Nat → Option Src) (ws : List (Nat × Sym × Nat)) : Nat → Option Src :=
  if w13 then fP else stF fP ws

/-- `N`'s map after the walk's stores. -/
def fNw (w13 : Bool) (fN : Nat → Option Src) (ws : List (Nat × Sym × Nat)) : Nat → Option Src :=
  if w13 then stF fN ws else fN

/-- The stores' region. -/
def rWof (w13 : Bool) : Nat := if w13 then 13 else 11

theorem gC_nil' [Kraken.Labels] (σ : List (Nat × Sym)) (env : Env) (d2 : MachineData) :
    gC σ [] [] env d2 = gOf σ env := rfl

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A walk storing in `P` or `N`, then `memcpy` from `P` to `N`**, from a cut with `QF`. -/
theorem qf_call (hr : r.Ok rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hcp : MemcpySpec rt Sc) {A B : Cut2} (hAr : A.rs = baseRs ++ nR3) (hlab : A.labels = labsIdx)
    {cj w : Nat} {c91 c92 c95 c96 : BitVec 64} {fP fN : Nat → Option Src} {mid mid' : Option Nat}
    {E : List FNode → FNode → (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S A (QF rt r cj w c91 c92 c95 c96 fP fN mid E) g st) (h96 : c96 ≠ 0)
    {lv : List Leaf} {lf : Leaf} (hw : run code jt lcuts A.i A.S = some lv) (hlv : LeavesOf lv lf)
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 96 < q.1)
    (hM : ∀ (P : FNode) (d0 : DataMem), P.a = g 89 → P.At d0 → P.vals.length = 11 →
      XMap g d0 st.data.dmem P.a P.a fP → MidG mid P g →
      MidG mid' P (gOf σ (A.envAt r.k g st.data)))
    {p : Nat} (w13 : Bool) {ws : List (Nat × Sym × Nat)} {od os len : Nat}
    (hc : callSt A B "memcpy" σ p (rWof w13) ws 13 od 11 os len lf = true)
    (hv : ∀ q ∈ ws, ∀ j, q.2.1 = .var j → j < 96) (hws : ∀ q ∈ ws, q.1 + q.2.2 ≤ 464)
    (hod : od + len ≤ 464) (hos : os + len ≤ 464) (hlen : 0 < len) :
    Eventually (step1 Host.exe)
      (r.In S B (QF rt r cj w c91 c92 c95 c96 (fPw w13 fP ws)
        (cpF (fNw w13 fN ws) (fPw w13 fP ws) od os len) mid' E)) st := by
  obtain ⟨ns, nR, nT, v, d0, P, hcx, e91, e92, e95, e96, hP, hPa, hPL, hPh, hRh, hag, hmP, hmN, hMid,
    hE⟩ := hA.p
  simp only [callSt, Bool.and_eq_true] at hc
  have hcl := callLeaf_sound hc.1
  have hb := hcx.base.1
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hrt0 := hrt
  obtain ⟨-, σr, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -⟩ := hrt0
  have hPs : P.size = 464 := size_int hPh
  set ex := vecBlock 2 c91.toNat c92.toNat ++ newBlk c96 464 with hex
  have hnew : newBlk c96 464 = [(c96, 464)] := by simp only [newBlk, h96, ↓reduceIte]
  set nb := (g 31, 128 * r.prog.length) ::
    bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ (flatBlocks ns ++ ex)
    with hnb
  have hflat : ∀ y ∈ flatBlocks ns, y ∈ nb := fun y hy =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy))
  have hxP : (P.a, P.size) ∈ nb := hflat _ (node_mem_flat hP)
  have hxNex : ((c96, 464) : HeapBlock) ∈ ex := List.mem_append_right _ (by rw [hnew]; exact List.mem_singleton_self _)
  have hxN : ((c96, 464) : HeapBlock) ∈ nb := List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hxNex))
  have hlive : ∀ y ∈ nb, y ∈ σr.live := fun y hy => (how y hy).2.1
  have hnwb : ∀ y ∈ nb, NoWrap y.1 y.2 := fun y hy => (hrtσ.2.1.1.2.2 y (hlive y hy)).2.1
  have hltb : ∀ y ∈ nb, y.1.toNat + y.2 < 2 ^ 64 := fun y hy =>
    (hrtσ.2.1.1.2.2 y (hlive y hy)).2.2.2.2.2
  have hap : ∀ y ∈ nb, ∀ z ∈ nb, y ≠ z → Apart y.1 y.2 z.1 z.2 := fun y hy z hz hne =>
    ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 (hlive y hy) (hlive z hz) hne
  have hndF : ∀ y ∈ flatBlocks ns, y ≠ ((c96, 464) : HeapBlock) := by
    intro y hy he
    have h2 := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.1
    exact (List.nodup_append.mp h2).2.2 y hy _ hxNex he
  have hPN : (P.a, P.size) ≠ ((c96, 464) : HeapBlock) := hndF _ (node_mem_flat hP)
  have hPnw : NoWrap P.a 464 := hPs ▸ hnwb (P.a, P.size) hxP
  have hNnw : NoWrap c96 464 := hnwb ((c96, 464) : HeapBlock) hxN
  have hapPN : Apart P.a 464 c96 464 := by have := hap (P.a, P.size) hxP ((c96, 464) : HeapBlock) hxN hPN; rwa [hPs] at this
  -- the regions
  have hq11 : (A.regions g)[11]? = some (g 89, 464) := by rw [Cut.regions_get, hAr]; rfl
  have hq12 : (A.regions g)[12]? = some (g 95, 368) := by rw [Cut.regions_get, hAr]; rfl
  have hq13 : (A.regions g)[13]? = some (g 96, 464) := by rw [Cut.regions_get, hAr]; rfl
  have hqX : (A.envAt r.k g st.data).regions[11]? = some (P.a, 464) := by rw [hPa]; exact hq11
  have hqN : (A.envAt r.k g st.data).regions[13]? = some (c96, 464) := by rw [← e96]; exact hq13
  have hqW : (A.envAt r.k g st.data).regions[rWof w13]? =
      some ((if w13 then c96 else P.a), 464) := by
    cases w13
    · exact hqX
    · exact hqN
  have hxW : ((if w13 then c96 else P.a), 464) ∈ nb := by
    cases w13
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hPs]; exact hxP
    · simpa using hxN
  have hWnw : NoWrap (if w13 then c96 else P.a) 464 := by cases w13 <;> simpa
  refine walk_one hr.1 hA hw hlv ?_ fun st1 ⟨hm, _, hpc⟩ => ?_
  · rw [hcl.stop]
    show (Host.addrOf (r.k + A.ret)).toBitVec = _
    rw [hcl.ret]
  rw [hcl.stop] at hpc
  -- the regions past the base ones: `P`, the right half, `N`
  have hext : ∀ q b m, 11 ≤ q → (A.regions g)[q]? = some (b, m) → ∀ i < m,
      InRegions (flatBlocks ns ++ ex) (b + BitVec.ofNat 64 i) := by
    intro q b m hq11' hbq i hi
    obtain ⟨x, hx, rfl, rfl⟩ := regions_extra hAr hbq hq11'
    rw [show nR3 = [(89, 464), (95, 368), (96, 464)] from rfl] at hx
    have hy : ∃ y ∈ flatBlocks ns ++ ex, y.1 = g x.1 ∧ x.2 ≤ y.2 := by
      have hq3 : q - 11 < 3 := (List.getElem?_eq_some_iff.mp hx).1
      have : q - 11 = 0 ∨ q - 11 = 1 ∨ q - 11 = 2 := by omega
      rcases this with h0 | h0 | h0 <;> rw [h0] at hx <;> simp only [List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq] at hx <;> subst hx
      · exact ⟨(P.a, P.size), List.mem_append_left _ (node_mem_flat hP), hPa, by simp only; omega⟩
      · exact ⟨(nR.a, nR.size), List.mem_append_left _ (node_mem_flat hcx.hR), hcx.hRa, nR.size_ge⟩
      · exact ⟨((c96, 464) : HeapBlock), List.mem_append_right _ hxNex, e96.symm, le_rfl⟩
    obtain ⟨y, hy, hy1, hy2⟩ := hy
    refine ⟨y, hy, ?_⟩
    rw [← hy1]
    exact held_in hrt (List.mem_cons_of_mem _ (List.mem_append_right _ hy)) (by omega)
  have hlimX : ∀ a, InLim (A.envAt r.k g st.data) ((0, 0, fsz) :: wsLim (rWof w13) ws) a →
      InLim (A.envAt r.k g st.data) [(0, 0, fsz)] a ∨
        InRange (if w13 then c96 else P.a) 464 a := by
    rintro a ⟨q, hqm, b, sz, hbq, h1, h2⟩
    rcases List.mem_cons.mp hqm with rfl | hqm
    · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩
    · obtain ⟨q', hq'm, rfl⟩ := List.mem_map.mp hqm
      simp only at hbq h1 h2
      rw [hqW, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      have hqb := hws q' hq'm
      exact .inr ((inRange_iff hWnw).mpr ⟨by omega, by omega⟩)
  have hWin : ∀ a, InRange (if w13 then c96 else P.a) 464 a → InRegions (flatBlocks ns ++ ex) a := by
    intro a h
    cases w13
    · exact ⟨(P.a, P.size), List.mem_append_left _ (node_mem_flat hP), by rw [hPs]; simpa using h⟩
    · exact ⟨((c96, 464) : HeapBlock), List.mem_append_right _ hxNex, by simpa using h⟩
  have hrdi : reg st1.data .rdi = g 96 + BitVec.ofNat 64 od := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hcl.rdi]
    exact eval_ptr hq13 od
  have hrsi : reg st1.data .rsi = g 89 + BitVec.ofNat 64 os := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hcl.rsi]
    exact eval_ptr hq11 os
  have hrdx : (reg st1.data .rdx).toNat = len := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hcl.rdx]
    show (BitVec.ofNat 64 len).toNat = len
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hapDS : Apart (g 96 + BitVec.ofNat 64 od) len (g 89 + BitVec.ofNat 64 os) len := by
    rw [e96, ← hPa]
    have h1 := Coll.apart_sub (ProverAsm.Bus.X64.BTree.apart_symm hapPN) hod (hltb ((c96, 464) : HeapBlock) hxN)
    exact ProverAsm.Bus.X64.BTree.apart_symm
      (Coll.apart_sub (ProverAsm.Bus.X64.BTree.apart_symm h1) hos (by rw [← hPs]; exact hltb (P.a, P.size) hxP))
  refine (mem_call hr hS hSc hcp hA hb (take_rs hAr) hlab hext hm hpc hcl.rsp
    hcl.ww (fun a h => (hlimX a h).imp id (hWin a)) hq13 (by omega) hq11 hrdi hrsi hrdx hlen hod hos
    (fun hm' hdf => ⟨⟨stackOk_zero hm'.1, hm'.2.1, hm'.2.2.1, hm'.2.2.2.1, hm'.2.2.2.2.1,
      by show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi)
          (reg st1.data .rdx).toNat; rw [hrdi, hrsi, hrdx]; exact hapDS, hm'.2.2.2.2.2⟩, hm'.1, hdf⟩) hcl.ok hcl.cov hcl.len
    hcl.al hcl.bd
    (P' := QF rt r cj w c91 c92 c95 c96 (fPw w13 fP ws) (cpF (fNw w13 fN ws) (fPw w13 fP ws) od os len)
      mid' E)
    fun d2 hb2 hso2 hby2 => ?_).mono fun st2 h => ⟨_, h⟩
  rw [gC_nil']
  have hg' : ∀ j ≤ 96, gOf σ (A.envAt r.k g st.data) j = g j := fun j hj =>
    Coll.gOf_none (lookup_gt hσ hj)
  -- memory: the leaf's, then the call's
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InLim (A.envAt r.k g st.data)
      ((0, 0, fsz) :: wsLim (rWof w13) ws)) := hm.sameOutside_within hA.wf hcl.ww
  have hc0 : A.rs[0]? = some (17, fsz + 8) := by rw [hAr]; rfl
  have hscr : ∀ a, InLim (A.envAt r.k g st.data) [(0, 0, fsz)] a → scratchRet r.m0 S a :=
    fun a h => Coll.lim0_scratch hr.2 hS hA hc0 h
  have hNlt : c96.toNat + 464 < 2 ^ 64 := hltb ((c96, 464) : HeapBlock) hxN
  have hPlt : P.a.toNat + 464 < 2 ^ 64 := by have := hltb (P.a, P.size) hxP; simp only at this; rw [hPs] at this; exact this
  have hdstN : ∀ a, InRange (g 96 + BitVec.ofNat 64 od) len a → InRange c96 464 a := by
    intro a h
    rw [e96, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)] at h
    exact (inRange_iff hNnw).mpr ⟨by omega, by omega⟩
  have hW2 : ∀ y ∈ [(P.a, P.size), ((c96, 464) : HeapBlock)], y ∈ nb := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hxP
    · exact hxN
  have hWreg : ∀ a, InRange (if w13 then c96 else P.a) 464 a → InRegions [(P.a, P.size), ((c96, 464) : HeapBlock)] a := by
    intro a h
    cases w13
    · exact ⟨(P.a, P.size), List.mem_cons_self, by show InRange P.a P.size a; rw [hPs]; simpa using h⟩
    · exact ⟨((c96, 464) : HeapBlock), by simp, by simpa using h⟩
  have hR1 : ∀ a, InLim (A.envAt r.k g st.data) ((0, 0, fsz) :: wsLim (rWof w13) ws) a →
      scratchRet r.m0 S a ∨ InRegions [(P.a, P.size), ((c96, 464) : HeapBlock)] a := fun a h =>
    (hlimX a h).imp (hscr a) (hWreg a)
  have hso : SameOutside st.data.dmem d2.dmem (fun a ↦ scratchRet r.m0 S a ∨ InRegions [(P.a, P.size), ((c96, 464) : HeapBlock)] a) :=
    fun a ha => (hso2 a fun h => ha (h.imp id fun h => ⟨((c96, 464) : HeapBlock), by simp, hdstN a h⟩)).trans
      (hs1 a fun h => ha (hR1 a h))
  -- the other nodes
  have hagO : ∀ m ∈ ns, m.a ≠ P.a → AgreeBlks [(m.a, m.size)] st.data.dmem d2.dmem := by
    intro m hm' hmP
    refine agree_other hr.2 hrt hW2 hso (fun a h => h) (b := (m.a, m.size)) (hflat _ (node_mem_flat hm'))
      fun h => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact hmP (congrArg Prod.fst h)
    · exact hndF _ (node_mem_flat hm') h
  -- the leaf's stores: the written block's map; the other's bytes kept
  have hkeep1 : ∀ y ∈ nb, y ∉ [((if w13 then c96 else P.a), 464)] → ∀ t < y.2,
      st1.data.dmem.get? (y.1 + BitVec.ofNat 64 t) = st.data.dmem.get? (y.1 + BitVec.ofNat 64 t) :=
    fun y hy hyW t ht => agree_other hr.2 hrt (W := [((if w13 then c96 else P.a), 464)])
      (fun z hz => by rw [List.mem_singleton] at hz; subst hz; exact hxW) hs1
      (fun a h => (hlimX a h).imp (hscr a) fun h => ⟨_, List.mem_singleton_self _, h⟩) hy hyW y
      (List.mem_singleton_self _) t ht
  have hv' : ∀ q ∈ ws, ∀ j, q.2.1 = .var j → j < 96 ∧ (A.envAt r.k g st.data).vars j = g j :=
    fun q hq j hj => ⟨hv q hq j hj, rfl⟩
  have hmP1 : XMap g d0 st1.data.dmem P.a P.a (fPw w13 fP ws) := by
    cases w13
    · exact xmap_leaf hm hqX hmP hc.2 hv'
    · exact hmP.keep fun t ht => hkeep1 (P.a, P.size) hxP (by
        simp only [↓reduceIte, List.mem_singleton]
        first | done | exact fun h => hPN (by rw [h]))
        t (by show t < P.size; rw [hPs]; exact ht)
  have hmN1 : XMap g d0 st1.data.dmem P.a c96 (fNw w13 fN ws) := by
    cases w13
    · exact hmN.keep fun t ht => hkeep1 ((c96, 464) : HeapBlock) hxN (by
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
        first | done | exact fun h => hPN (by rw [hPs]; exact h.symm)) t ht
    · exact xmap_leaf hm hqN hmN hc.2 hv'
  -- the copy
  have hPd2 : ∀ t < 464, d2.dmem.get? (P.a + BitVec.ofNat 64 t) =
      st1.data.dmem.get? (P.a + BitVec.ofNat 64 t) := by
    intro t ht
    refine hso2 _ fun h => h.elim (fun h => ?_) fun h => ?_
    · exact live_off_stack hr.2 hnf (hlive (P.a, P.size) hxP) (by show t < P.size; rw [hPs]; exact ht) h
    · exact not_inRange_of_apart hPnw hNnw hapPN ht (hdstN _ h)
  have hNd2 : ∀ t < 464, ¬(od ≤ t ∧ t < od + len) → d2.dmem.get? (c96 + BitVec.ofNat 64 t) =
      st1.data.dmem.get? (c96 + BitVec.ofNat 64 t) := by
    intro t ht hn
    refine hso2 _ fun h => h.elim (fun h => ?_) fun h => hn ?_
    · exact live_off_stack hr.2 hnf (hlive ((c96, 464) : HeapBlock) hxN) ht h
    · rw [e96, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
  have hmP2 : XMap g d0 d2.dmem P.a P.a (fPw w13 fP ws) := hmP1.keep hPd2
  have hmN2 : XMap g d0 d2.dmem P.a c96 (cpF (fNw w13 fN ws) (fPw w13 fP ws) od os len) :=
    hmN1.copy hmP1 hos (fun t ht => by
      have := hby2 t ht
      rwa [e96, ← hPa] at this) hNd2
  have hlow : gLow (gOf σ (A.envAt r.k g st.data)) = gLow g := funext fun j => by
    unfold gLow; split
    · rename_i hj; exact hg' j (by omega)
    · rfl
  refine ⟨ns, nR, nT, v, d0, P, Ctx.ghosts (g := g) (fun j hj => hg' j (by omega))
      (hcx.withBase ⟨hb2, hcx.base.2⟩),
    by rw [hg' 91 (by omega)]; exact e91, by rw [hg' 92 (by omega)]; exact e92,
    by rw [hg' 95 (by omega)]; exact e95, by rw [hg' 96 (by omega)]; exact e96, hP,
    by rw [hg' 89 (by omega)]; exact hPa, hPL, hPh, hRh, fun m hm' hmP b hb' t ht => ?_,
    hmP2.ghosts fun j hj => hg' j (by omega), hmN2.ghosts fun j hj => hg' j (by omega),
    hM P d0 hPa (hcx.at0 P hP) hPL hmP hMid, by rw [hlow]; exact hE⟩
  rw [List.mem_singleton] at hb'
  subst hb'
  rw [hagO m hm' hmP _ (List.mem_singleton_self _) t ht]
  exact hag m hm' hmP _ (List.mem_singleton_self _) t ht

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
