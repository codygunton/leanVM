module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.SplitFacts
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Swap
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Stop

/-!
# A full leaf's split: the steps, generic in the key's index

Each step from one of the split's cuts takes its walk (`run … = some leaves`, the leaves' shape)
and the walk's checks as hypotheses; `SplitWalk.lean` gives them for each `i`, decided on the walks.

- `sa_step`: `SA i` to `.LBB188_329` (`malloc` failed: `st329_leaf`) or `SB i`.
- `copy_call`: a walk to a `memcpy` or `memmove` call within the leaf and the new node, to the cut
  after it; `SCtx` kept, the copied bytes and the leaf's writes to the step's own facts.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop} {rel : Option (BitVec 64 → Prop)}

/-! ## The cuts' regions -/

/-- A cut of the split: the base regions, the leaf (`80`) and the new node (`81`). -/
structure SCut (A : Cut2) : Prop where
  rs : A.rs = baseRs ++ sRs
  labels : A.labels = labsIdx

theorem SCut.base {A : Cut2} (h : SCut A) : Coll.BaseOk A = true := by
  rw [Coll.BaseOk, h.rs, h.labels]; rfl

theorem SCut.r0 {A : Cut2} (h : SCut A) : A.rs[0]? = some (17, fsz + 8) := by rw [h.rs]; rfl

theorem SCut.len {A : Cut2} (h : SCut A) : A.rs.length = 13 := by rw [h.rs]; rfl

section
variable [Host] {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData}

theorem SCut.r11 (h : SCut A) : (A.envAt k g d).regions[11]? = some (g 80, 368) := by
  show (A.regions g)[11]? = _
  rw [Cut.regions_get, h.rs]; rfl

theorem SCut.r12 (h : SCut A) : (A.envAt k g d).regions[12]? = some (g 81, 368) := by
  show (A.regions g)[12]? = _
  rw [Cut.regions_get, h.rs]; rfl

theorem SCut.base11 (h : SCut A) : (A.envAt k g d).base 11 = g 80 := Env.base_eq h.r11

theorem SCut.base12 (h : SCut A) : (A.envAt k g d).base 12 = g 81 := Env.base_eq h.r12

/-- A byte the walk writes in the leaf or the new node is in one of them. -/
theorem SCut.inLimH (h : SCut A) {l : List (Nat × Nat × Nat)}
    (hl : l.all (fun q => (q.1 == 11 || q.1 == 12) && decide (q.2.2 ≤ 368)) = true)
    (hwf : (A.envAt k g d).WFRo) {a : BitVec 64} (ha : InLim (A.envAt k g d) l a) :
    InRange (g 80) 368 a ∨ InRange (g 81) 368 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  obtain ⟨h1112 | h1112, hle⟩ := hq'
  · rw [h1112, h.r11, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw := hwf.noWrap 11 _ _ h.r11
    exact .inl ((inRange_iff hnw).mpr ⟨by omega, by omega⟩)
  · rw [h1112, h.r12, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw := hwf.noWrap 12 _ _ h.r12
    exact .inr ((inRange_iff hnw).mpr ⟨by omega, by omega⟩)

end

/-! ## Known words, new regions -/

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **More known words at a cut** (first), which the machine holds. -/
theorem At2.addWords (hA : At2 k m0 fsz Out H A P g st rel) {ws : List Write}
    (hk : ∀ w ∈ ws, ∀ i < w.n,
      st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    At2 k m0 fsz Out H { A with words := ws ++ A.words } P g st rel :=
  ⟨hA.pc, hA.fixed, hA.wf,
    { hA.m with
      known := fun w hw i hi => (List.mem_append.mp hw).elim (fun h => hk w h i hi)
        fun h => hA.m.known w h i hi },
    hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

end

/-- A word's bytes, as a known word's of literal value. -/
theorem wordAt_bytes {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hv : v < 2 ^ 64) : ∀ i < n,
      d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 v) i) := fun i hi => by
  rw [WordAt.get? h hi, ProverAsm.Bus.X64.byteOf_ofNat hv]

/-- A word of literal value from its bytes. -/
theorem wordAt_of_bytes {d : DataMem} {a : BitVec 64} {n v : Nat} (hv : v < 256 ^ n)
    (h64 : v < 2 ^ 64)
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 v) i)) :
    WordAt d a n v :=
  wordAt_of_digits hv fun i hi => by rw [h i hi, ProverAsm.Bus.X64.byteOf_ofNat h64]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData} {k : Nat} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **New regions, blocks the function holds** (from `p` on, born): fresh. -/
theorem fresh_nb (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Coll.BaseOk c = true) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} (hp : 11 ≤ p)
    (hbase : ∀ j < 11, (B.regions g')[j]? = (c.regions g)[j]?) {nb : List HeapBlock}
    (hrt : RtIn Tb rt σ0 m0 nb st.data)
    (hblk : ∀ j, 11 ≤ j → ∀ x, (B.regions g')[j]? = some x → x ∈ nb)
    (hinj : ∀ j1 j2 x1 x2, 11 ≤ j1 → 11 ≤ j2 → j1 ≠ j2 → (B.regions g')[j1]? = some x1 →
      (B.regions g')[j2]? = some x2 → x1 ≠ x2)
    (hborn : ∀ j, p ≤ j → j < B.rs.length → j ∈ B.born) {d' : MachineData}
    (hk : Kept st.data.dmem d'.dmem) : Fresh2 m0 d' (Out σ0 S m0) B g' p := by
  have hrt0 := hrt
  obtain ⟨-, σ, hrt', -, -, -, how, -, -⟩ := hrt0
  intro r hr b n hb
  have hx := hblk r (by omega) _ hb
  have hl := (how.2 _ hx).2.1
  obtain ⟨hmap, hnw, -, -, -, hlt⟩ := hrt'.2.1.1.2.2 _ hl
  have hrB : r < B.rs.length := regions_lt (B := B.toCut) (g' := g') hb
  refine ⟨fun i hi => hk _ (hmap i hi), hnw, fun r2 b2 n2 hne hb2 _ => ?_,
    fun h => absurd (hborn r hr hrB) h, fun _ i hi => ?_⟩
  · rcases Nat.lt_or_ge r2 11 with h2 | h2
    · rw [hbase r2 h2] at hb2
      have hnw2 := hA.wf.noWrap r2 b2 n2 hb2
      have h0 : 0 < n2 := base_pos hc h2 hb2
      exact Coll.apart_base hpre hS hA hc hrt hx h2 hb2 hnw2 h0
    · have hx2 := hblk r2 h2 _ hb2
      exact ProverAsm.Bus.X64.BTree.apart_of_mem hrt'.2.1.1.2.1 hl (how.2 _ hx2).2.1
        (hinj r r2 _ _ (by omega) h2 (Ne.symm hne) hb hb2)
  · rcases (how.2 _ hx).2.2 i hi with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

end

/-- The leaf's and the new node's addresses differ. -/
theorem sctx_ne [Host] {rt : Runtime} {r : Run} {cj w : Nat} {ns : List FNode} {n : FNode}
    {g : Nat → BitVec 64} {d : MachineData} (h : SCtx rt r cj w ns n g d) : g 80 ≠ g 81 := by
  intro he'
  have hW := sctx_W h
  obtain ⟨hP, -, -, -, hn, hna, hh0, -⟩ := h
  have hrt := hP.1.2.2.2.2.2.2.2.2.2.2.2
  have hnd := (List.nodup_append.mp (List.nodup_append.mp (RtIn.nodup hrt)).2.1).2.2
  exact hnd (g 81, 368) (by
    have := node_mem_flat hn
    rwa [show n.size = 368 by simp [FNode.size, hh0], hna, he'] at this)
    _ (List.mem_singleton_self _) rfl

/-- **A split cut's node regions new at an edge** (from `p ≥ 11`, born): fresh. -/
theorem fresh_s [Host] {rt : Runtime} {S : Nat} {r : Run} (hr : r.Ok rt S) (hS : fsz ≤ S)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S c P g st) (hc : Coll.BaseOk c = true)
    {B : Cut2} (hB : SCut B) (hborn : B.born = [11, 12]) {cj w : Nat} {ns : List FNode} {n : FNode}
    (hctx : SCtx rt r cj w ns n g st.data) {g' : Nat → BitVec 64} (hg : ∀ j ∈ ctxG, g' j = g j)
    {p : Nat} (hp : 11 ≤ p) (hbase : ∀ j < 11, (B.regions g')[j]? = (c.regions g)[j]?)
    {d' : MachineData} (hk : Kept st.data.dmem d'.dmem) : Fresh2 r.m0 d' (Out r.σ0 S r.m0) B g' p := by
  have e : ∀ j, j ∈ ctxG → g' j = g j := hg
  have hrt := hctx.1.1.2.2.2.2.2.2.2.2.2.2.2
  have e11 : (B.regions g')[11]? = some (g 80, 368) := by
    rw [Cut.regions_get, hB.rs, ← e 80 (by decide)]; rfl
  have e12 : (B.regions g')[12]? = some (g 81, 368) := by
    rw [Cut.regions_get, hB.rs, ← e 81 (by decide)]; rfl
  have hne' := sctx_ne hctx
  refine fresh_nb hr.2 hS hA hc hp hbase hrt (fun j hj x hx => ?_)
    (fun j1 j2 x1 x2 h1 h2 hne hx1 hx2 => ?_) (fun j hj hj' => ?_) hk
  · have hj' : j < 13 := by have := regions_lt (B := B.toCut) hx; rwa [hB.len] at this
    obtain rfl | rfl : j = 11 ∨ j = 12 := by omega
    · rw [e11, Option.some.injEq] at hx
      subst hx
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (sctx_W hctx _ List.mem_cons_self))
    · rw [e12, Option.some.injEq] at hx
      subst hx
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (sctx_W hctx _ (by simp)))
  · have hj1 : j1 < 13 := by have := regions_lt (B := B.toCut) hx1; rwa [hB.len] at this
    have hj2 : j2 < 13 := by have := regions_lt (B := B.toCut) hx2; rwa [hB.len] at this
    obtain rfl | rfl : j1 = 11 ∨ j1 = 12 := by omega
    all_goals obtain rfl | rfl : j2 = 11 ∨ j2 = 12 := by omega
    all_goals try exact absurd rfl hne
    · rw [e11] at hx1; rw [e12] at hx2; cases hx1; cases hx2
      exact fun h => hne' (congrArg Prod.fst h)
    · rw [e12] at hx1; rw [e11] at hx2; cases hx1; cases hx2
      exact fun h => hne' (congrArg Prod.fst h).symm
  · have hj13 : j < 13 := by rwa [hB.len] at hj'
    rw [hborn]
    obtain rfl | rfl : j = 11 ∨ j = 12 := by omega
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- A byte written over a word's low byte (`movb`): its low byte. -/
theorem setWidth_replaceLow8 (x : BitVec 64) (b : BitVec 8) : (x.replaceLow b).setWidth 8 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := x.drop 8) (y := b) (i := j)
  simp only [hj, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hj, BitVec.getLsbD_eq_getElem (by omega)] at h
  simpa [hj, show j < 64 by omega] using h

/-- Two words with the same low byte have the same byte `0`. -/
theorem byteOf0_congr {x y : BitVec 64} (h : x.setWidth 8 = y.setWidth 8) :
    byteOf x 0 = byteOf y 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at this
  unfold byteOf
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  exact this

/-- `sideS`'s low byte is `1`. -/
theorem sideS_byte [Kraken.Labels] (env : Env) :
    byteOf (sideS.eval env) 0 = byteOf ((Sym.lit 1).eval env) 0 := by
  show byteOf (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8
    (BinOp.apply .sub .W64 (env.vars 83) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 1))) 0 =
    byteOf (BitVec.ofNat 64 1) 0
  generalize BinOp.apply .sub .W64 (env.vars 83) (BitVec.ofNat 64 1) = z
  show byteOf (BitVec.setWidth 64 (BitVec.setWidth 32
    (z.replaceLow (BitVec.setWidth 8 (BitVec.ofNat 64 1))))) 0 = byteOf (BitVec.ofNat 64 1) 0
  apply byteOf0_congr
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
    setWidth_replaceLow8]

/-! ## `SA i`: the null test -/

/-- `malloc`'s result tested (`testq %rax, %rax`). -/
def c81 : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 81) (.var 81)) (.lit 0)

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **The null test**: `malloc` failed (`.LBB188_329`, a stop), or the new node (`SB i`). -/
theorem sa_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w i : Nat} {S0 S1 : SState}
    (hw : run code jt ecuts (SA' i).i (SA' i).S = some
      [⟨[(c81, true)], S0, .at stopAt⟩, ⟨[(c81, false)], S1, .at (SB i).i⟩])
    (rsp0 : S0.reg .rsp = some (.ptr 0 8)) (ok : edgeOk2 [] (SA' i) (SB i) 12 S1 [] = true)
    (hw1 : writesWithin S1 [] = true) (cov : (SA' i).dirty.all (covered [] [] (SA' i) (SB i)) = true)
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S (SA i) (PSA rt r cj w i) g st) :
    Eventually (step1 Host.exe) (fun st' => PnStop st' ∨ r.In S (SB i) (SP rt r cj w QSB) st') st := by
  obtain ⟨ns, n, hP, hl, he, hat, hn, hna, hh0, h11, -, hrf⟩ := hA.p
  have hnat := hat n hn
  have hb11 : ((SA i).envAt r.k g st.data).base 11 = g 80 := Env.base_eq (n := 368) rfl
  have hbase : Coll.BaseOk (SA' i) = true := rfl
  have hA' : r.At S (SA' i) (PSA rt r cj w i) g st :=
      At2.addWords hA (ws := len11 :: (if i ≤ 5 then [] else [side1])) fun w hw t ht => by
    rcases List.mem_cons.mp hw with rfl | hw
    · change t < 2 at ht
      change st.data.dmem.get? (((SA i).envAt r.k g st.data).base 11 + BitVec.ofNat 64 (362 + t)) =
        some (byteOf (BitVec.ofNat 64 11) t)
      rw [hb11, ← hna, ← Repr.addr_add]
      exact wordAt_bytes (v := 11) (by rw [← h11]; exact hnat.2.1) (by decide) t ht
    · by_cases hi5 : i ≤ 5
      · simp only [hi5, ↓reduceIte, List.not_mem_nil] at hw
      · simp only [hi5, ↓reduceIte, List.mem_singleton] at hw
        subst hw
        change t < 1 at ht
        obtain rfl : t = 0 := by omega
        have hk := hA.m.known ⟨0, slot 112, 4, sideS⟩
          (show _ ∈ (SA i).words from List.mem_append_right _ (by simp [splitW, hi5])) 0 (by decide)
        change st.data.dmem.get? (((SA i).envAt r.k g st.data).base 0 + BitVec.ofNat 64 (slot 112 + 0)) =
          some (byteOf ((Sym.lit 1).eval ((SA i).envAt r.k g st.data)) 0)
        rw [← sideS_byte]
        exact hk
  refine At2.walk hr.1 hA' hw ⟨trivial, trivial, trivial⟩ ⟨fun st' hlf => ?_, fun st' hlf => ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hlf
    exact (st329_leaf hr.1 hA' rfl (by decide) hm rsp0 hpc (hrf (by
      have := hc.1; simpa [c81, SBool.eval, Sym.eval, Chunk.eq64, Chunk.and64] using this))).mono fun _ h => .inl h
  · obtain ⟨hm, hc, hpc⟩ := hlf
    have hc1 : c81.eval ((SA' i).envAt r.k g st.data) = false := hc.1
    have h81 : g 81 ≠ 0 := by
      intro h0
      have : c81.eval ((SA' i).envAt r.k g st.data) = true := by
        show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 81) (g 81)) (BitVec.ofNat 64 0) = true
        rw [Chunk.eq64, Chunk.and64, h0]; rfl
      rw [hc1] at this
      cases this
    simp only [h81, ↓reduceIte] at hP
    have hdm : st'.data.dmem = st.data.dmem := Err.dmem_eq hm hA'.wf hw1
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA'.wf
    have hctx : SCtx rt r cj w ns n g st.data := ⟨hP, hl, he, fun m hm _ => hat m hm, hn, hna, hh0, h11, h81⟩
    have hctx' := SCtx.frame hr hctx (R := fun _ => False) (fun a _ => by rw [hdm]) hk hm.df
      (fun _ h => h.elim) (g' := gOf [] ((SA' i).envAt r.k g st.data)) fun _ _ => rfl
    have hrt := hP.1.2.2.2.2.2.2.2.2.2.2.2
    refine .done _ (.inr ⟨_, hA'.next (B := SB i) hm hpc ok ?_ (fun q hq => by cases hq)
      (fun q hq => by cases hq) (fun a h => ?_) ⟨ns, n, hctx', by rw [hdm]; exact hnat⟩⟩)
    · exact fresh_s hr hS hA' hbase (B := SB i) ⟨rfl, rfl⟩ rfl hctx (fun _ _ => rfl) (p := 12) (by omega)
        (fun j hj => by interval_cases j <;> rfl) hk
    · rcases h with h | h
      · rw [List.append_nil] at h
        exact .inl (covered_all (ex := []) (fun _ _ => rfl) cov h)
      · exact .inr h

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
