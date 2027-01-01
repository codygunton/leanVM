module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepKit

/-!
# A level of the climb: the facts along its walks

`Ctx`: the nodes `ns` in memory `d0` (the level's start, or the split's end), linked (`LinksD`), their
entries `k` fewer than the length; the key's entry `nT`; the detached right half `nR`; the
function's blocks (`PBase`, with `ex` besides the nodes'). `QI`: `Ctx`, a node `X` (base ghost `xb`)
getting an entry at `i` of its `L`, its bytes as the map `f` says of its bytes in `d0` (`XMap`), the
other nodes' bytes as in `d0`, and the facts `E` on the nodes.

- `qi_call`: a walk from a cut with `QI` that stores in `X` then calls `memmove(X + od, X + os, len)`
  returns to a cut with `QI` of the map composed.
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

variable {Tb : Prop} {rel : Option (BitVec 64 → Prop)}

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **A level's context**: the nodes `ns` in `d0`, linked, `k` entries out of them; the key's entry
`nT`, `v`; the right half `nR`, detached; the function's blocks in `d`. -/
structure Ctx (cj w : Nat) (ex : List HeapBlock) (k : Nat) (D : BitVec 64 → Prop)
    (ns : List FNode) (nR nT : FNode) (v : Nat × Nat × Nat × Nat) (d0 : DataMem)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : PBase rt r cj w ns ex g d
  links : LinksD ns (g 69) (g 70).toNat D
  ent : entries ns + k = (g 71).toNat
  at0 : ∀ m ∈ ns, m.At d0
  hT : nT ∈ ns
  hTa : nT.a = g 80
  hTv : nT.vals[(g 79).toNat]? = some v
  hTh : nT.h = 0
  hR : nR ∈ ns
  hRa : nR.a = g 95
  hRp : nR.p = 0
  hR69 : g 95 ≠ g 69
  mid : MidOk cj w g

/-- **An insert's progress** into `X` (base ghost `xb`) at `i` of its `L` entries: `Ctx`; `X`'s bytes
as `f` says of `d0`'s, the other nodes' as in `d0`; the facts `E`. -/
def QI (cj w : Nat) (ex : List HeapBlock) (k : Nat) (D : BitVec 64 → Prop) (xb L i : Nat)
    (f : Nat → Option Src) (E : List FNode → FNode → (Nat → BitVec 64) → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns nR nT v d0 X, Ctx rt r cj w ex k D ns nR nT v d0 g d ∧ X ∈ ns ∧ X.a = g xb ∧
    X.vals.length = L ∧ i ≤ L ∧ L < 11 ∧ 0 < X.h ∧ nR.h + 1 = X.h ∧
    (∀ m ∈ ns, m.a ≠ X.a → AgreeBlks [(m.a, m.size)] d0 d.dmem) ∧ XMap g d0 d.dmem X.a X.a f ∧
    E ns X (gQ g)

end

/-! ## Ghosts -/

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

theorem pbase_ghosts {cj w : Nat} {ns : List FNode} {ex : List HeapBlock} {g g' : Nat → BitVec 64}
    {d : MachineData} (hg : ∀ j < 96, g' j = g j) (h : PBase rt r cj w ns ex g d) :
    PBase rt r cj w ns ex g' d := by
  obtain ⟨hb, hcj, h67, h72, hlo, hhi, h74, h71, hvo⟩ := h
  refine ⟨blkG_ghosts (fun j hj => hg j (by
    simp only [blkGhosts, List.mem_cons, List.not_mem_nil, or_false] at hj; omega)) hb, hcj, ?_, ?_,
    hlo, hhi, ?_, ?_, hvo⟩
  · rw [hg 67 (by omega)]; exact h67
  · rw [hg 72 (by omega), hg 31 (by omega)]; exact h72
  · rw [hg 74 (by omega), hg 31 (by omega)]; exact h74
  · rw [hg 71 (by omega)]; exact h71

omit [Kraken.Labels] in
theorem midOk_ghosts {cj w : Nat} {g g' : Nat → BitVec 64} (hg : ∀ j < 96, g' j = g j)
    (h : MidOk cj w g) : MidOk cj w g' := by
  unfold MidOk at h ⊢
  rw [hg 91 (by omega), hg 93 (by omega)]
  exact h

theorem Ctx.ghosts {cj w : Nat} {ex : List HeapBlock} {k : Nat} {D : BitVec 64 → Prop}
    {ns : List FNode} {nR nT : FNode} {v : Nat × Nat × Nat × Nat} {d0 : DataMem}
    {g g' : Nat → BitVec 64} {d : MachineData} (hg : ∀ j < 96, g' j = g j)
    (h : Ctx rt r cj w ex k D ns nR nT v d0 g d) : Ctx rt r cj w ex k D ns nR nT v d0 g' d where
  base := pbase_ghosts hg h.base
  links := by rw [hg 69 (by omega), hg 70 (by omega)]; exact h.links
  ent := by rw [hg 71 (by omega)]; exact h.ent
  at0 := h.at0
  hT := h.hT
  hTa := by rw [hg 80 (by omega)]; exact h.hTa
  hTv := by rw [hg 79 (by omega)]; exact h.hTv
  hTh := h.hTh
  hR := h.hR
  hRa := by rw [hg 95 (by omega)]; exact h.hRa
  hRp := h.hRp
  hR69 := by rw [hg 95 (by omega), hg 69 (by omega)]; exact h.hR69
  mid := midOk_ghosts hg h.mid

/-- The context with the function's blocks in another state. -/
theorem Ctx.withBase {cj w : Nat} {ex : List HeapBlock} {k : Nat} {D : BitVec 64 → Prop}
    {ns : List FNode} {nR nT : FNode} {v : Nat × Nat × Nat × Nat} {d0 : DataMem}
    {g : Nat → BitVec 64} {d d' : MachineData} (h : Ctx rt r cj w ex k D ns nR nT v d0 g d)
    (hb : PBase rt r cj w ns ex g d') : Ctx rt r cj w ex k D ns nR nT v d0 g d' :=
  ⟨hb, h.links, h.ent, h.at0, h.hT, h.hTa, h.hTv, h.hTh, h.hR, h.hRa, h.hRp, h.hR69, h.mid⟩

theorem QI.ghosts {cj w : Nat} {ex : List HeapBlock} {k : Nat} {D : BitVec 64 → Prop}
    {xb L i : Nat} (hxb : xb < 101) {f : Nat → Option Src} {E : List FNode → FNode → (Nat → BitVec 64) → Prop}
    {g g' : Nat → BitVec 64} {d : MachineData} (hg : ∀ j < 101, g' j = g j)
    (h : QI rt r cj w ex k D xb L i f E g d) : QI rt r cj w ex k D xb L i f E g' d := by
  obtain ⟨ns, nR, nT, v, d0, X, hc, hX, hXa, rest⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := rest
  have hlow : gQ g' = gQ g := funext fun j => by
    unfold gQ; split
    · rename_i hj; exact hg j (by omega)
    · rfl
  exact ⟨ns, nR, nT, v, d0, X, hc.ghosts fun j hj => hg j (by omega), hX, by rw [hg xb hxb]; exact hXa, h1, h2, h3, h4, h5,
    h6, h7.ghosts fun j hj => hg j (by omega), by rw [hlow]; exact h8⟩

end

/-! ## A copy within the node -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

omit [Host] in
/-- A store's bytes, the leaf's: `stF`'s claim. -/
theorem xmap_leaf [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {rX : Nat} {b a : BitVec 64} {g : Nat → BitVec 64} {d0 : DataMem} {f : Nat → Option Src}
    (hb : env.regions[rX]? = some (b, 464)) (hX : XMap g d0 env.mem0 a b f)
    {ws : List (Nat × Sym × Nat)} (hws : storesOk Sy rX ws = true)
    (hv : ∀ q ∈ ws, ∀ j, q.2.1 = .var j → j < 96 ∧ env.vars j = g j) :
    XMap g d0 m.dmem a b (stF f ws) := by
  simp only [storesOk, Bool.and_eq_true, List.all_eq_true] at hws
  obtain ⟨hw, hon⟩ := hws
  have hon' := onlyIn_spec hon
  intro t ht s hs
  rw [hm.mem rX b 464 hb t ht]
  unfold memByte
  -- the store covering `t`, else none
  suffices H : ∀ ws' : List (Nat × Sym × Nat), (∀ q ∈ ws', q ∈ ws) →
      ((∃ q ∈ ws', q.1 ≤ t ∧ t < q.1 + q.2.2) ∨ findWrite rX t Sy.mem = none) →
      stF f ws' t = some s → (match findWrite rX t Sy.mem with
        | some (v, k) => some (byteOf (v.eval env) k)
        | none => env.mem0.get? (b + BitVec.ofNat 64 t)) = s.get g d0 a by
    refine H ws (fun q h => h) ?_ hs
    rcases hon' t ht with ⟨q, hq, h1, h2⟩ | h
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact .inl ⟨q', hq', h1, h2⟩
    · exact .inr h
  intro ws' hsub hcov hs'
  induction ws' with
  | nil =>
    simp only [stF] at hs'
    rcases hcov with ⟨q, hq, -⟩ | h
    · cases hq
    · rw [h]; exact hX t ht s hs'
  | cons q ws' ih =>
    obtain ⟨o, v, n⟩ := q
    simp only [stF] at hs'
    by_cases hin : o ≤ t ∧ t < o + n
    · simp only [hin, and_self, ↓reduceIte] at hs'
      have hw' : wordsAt Sy rX o v n = true := hw (o, v, n) (hsub _ List.mem_cons_self)
      have hwq := wordsAt_spec hw' (t - o) (by omega)
      rw [show o + (t - o) = t by omega] at hwq
      rw [hwq]
      cases v with
      | var j =>
        simp only [symSrc, Option.some.injEq] at hs'
        subst hs'
        obtain ⟨hj, hej⟩ := hv (o, .var j, n) (hsub _ List.mem_cons_self) j rfl
        simp only [Src.get, gLow, hj, ↓reduceIte, Sym.eval, hej]
      | lit c =>
        simp only [symSrc, Option.some.injEq] at hs'
        subst hs'
        rfl
      | _ => simp [symSrc] at hs'
    · simp only [hin, ↓reduceIte] at hs'
      refine ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) ?_ hs'
      rcases hcov with ⟨q, hq, h1, h2⟩ | h
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd ⟨h1, h2⟩ hin
        · exact .inl ⟨q, hq, h1, h2⟩
      · exact .inr h

theorem gC_nil [Kraken.Labels] (A : Cut2) (k : Nat) (g : Nat → BitVec 64) (d d2 : MachineData) :
    gC [] [] [] (A.envAt k g d) d2 = g := rfl

theorem gOf_nil [Kraken.Labels] (A : Cut2) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    gOf [] (A.envAt k g d) = g := rfl

omit [Host] in
/-- A held block's bytes. -/
theorem held_in [Kraken.Labels] {σ0 : RtState} {m0 : MachineData} {nb : List HeapBlock}
    {d : MachineData} (hrt : RtIn Tb rt σ0 m0 nb d) {y : HeapBlock} (hy : y ∈ nb) {i : Nat}
    (hi : i < y.2) : InRange y.1 y.2 (y.1 + BitVec.ofNat 64 i) := by
  obtain ⟨σ, -, -, hnw, hlt, -, -⟩ := nb_block hrt hy
  exact ProverAsm.Bus.X64.BTree.inRange_off (by omega) (by unfold NoWrap at hnw; omega)

omit [Host] in
theorem allOf_mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllOf P l → ∀ a ∈ l, P a
  | [], _, _, h => by cases h
  | _ :: _, ⟨h1, h2⟩, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1
    · exact allOf_mem h2 a ha

/-- A walk's leaves: the one leaf `lf`, or a dead leaf (its condition never holds) and `lf`. -/
def LeavesOf (lv : List Leaf) (lf : Leaf) : Prop :=
  lv = [lf] ∨ ∃ l0 i c b, lv = [l0, lf] ∧ deadLeaf i c b l0 = true ∧
    ∀ [Kraken.Labels] (env : Env), c.eval env ≠ b

/-- **A walk to one leaf** (and dead ones): what holds there. -/
theorem walk_one {k : Nat} {m0 : MachineData} {fsz' : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {cuts : List Nat} (hp : Placed code k) (hA : At2 k m0 fsz' Out H A P g st rel) {lv : List Leaf}
    {lf : Leaf} (hw : run code jt cuts A.i A.S = some lv) (hlv : LeavesOf lv lf)
    (hret : lf.stop.RetOk (A.envAt k g st.data) k) {R : MachineState → Prop}
    (cont : ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  rcases hlv with rfl | ⟨l0, i, c, b, rfl, hd, hcb⟩
  · exact At2.walk hp hA hw ⟨hret, trivial⟩ ⟨cont, trivial⟩
  · simp only [deadLeaf, Bool.and_eq_true, decide_eq_true_eq] at hd
    refine At2.walk hp hA hw ⟨by show Stop.RetOk _ _ l0.stop; rw [hd.1]; trivial, hret, trivial⟩
      ⟨fun st' ⟨_, hc, _⟩ => absurd (allOf_mem hc _ hd.2) (hcb _), cont, trivial⟩

/-- **New regions, each a block the function holds** (from `p` on, born), the blocks of `B`'s
regions past the base ones distinct: fresh. -/
theorem fresh_many {σ0 : RtState} {cbs : List UInt8} {prog : List ProverAsm.Model.Execute.Op}
    {hints : List (Nat × List ProverAsm.Model.Execute.RHint)} {cbl : List HeapBlock}
    {m0 : MachineData} {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Coll.BaseOk c = true) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} (h11 : 11 ≤ p)
    (hbase : ∀ j < 11, (B.regions g')[j]? = (c.regions g)[j]?) {nb : List HeapBlock}
    (hrt : RtIn Tb rt σ0 m0 nb st.data) (blk : Nat → HeapBlock)
    (hblk : ∀ q b m, 11 ≤ q → (B.regions g')[q]? = some (b, m) → blk q ∈ nb ∧ (blk q).1 = b ∧
      m ≤ (blk q).2)
    (hinj : ∀ q1 q2 b1 m1 b2 m2, 11 ≤ q1 → 11 ≤ q2 → q1 ≠ q2 → (B.regions g')[q1]? = some (b1, m1) →
      (B.regions g')[q2]? = some (b2, m2) → blk q1 ≠ blk q2)
    (hborn : ∀ q, p ≤ q → q < B.rs.length → q ∈ B.born) {d' : MachineData}
    (hk : Kept st.data.dmem d'.dmem) : Fresh2 m0 d' (Out σ0 S m0) B g' p := by
  have hrt0 := hrt
  obtain ⟨-, σ, hrt', -, -, -, how, -, -⟩ := hrt0
  intro r hr b n hb
  obtain ⟨hx, hxb, hxn⟩ := hblk r b n (by omega) hb
  have hl := (how.2 _ hx).2.1
  obtain ⟨hmap, hnw, -, -, -, hlt⟩ := hrt'.2.1.1.2.2 _ hl
  have hrB : r < B.rs.length := regions_lt (B := B.toCut) (g' := g') hb
  have e0 : (blk r).1 + BitVec.ofNat 64 0 = b := by rw [BitVec.add_zero, hxb]
  refine ⟨fun i hi => hk _ (by rw [← hxb]; exact hmap i (by omega)),
    by rw [← hxb]; unfold NoWrap at hnw ⊢; omega, fun r2 b2 n2 hne hb2 _ => ?_,
    fun h => absurd (hborn r hr hrB) h, fun _ i hi => ?_⟩
  · rw [← e0]
    rcases Nat.lt_or_ge r2 11 with h2 | h2
    · rw [hbase r2 h2] at hb2
      have hnw2 := hA.wf.noWrap r2 b2 n2 hb2
      have h0 : 0 < n2 := by
        simp only [Coll.BaseOk, Bool.and_eq_true, beq_iff_eq] at hc
        have hrs' : c.rs[r2]? = baseRs[r2]? := by rw [← hc.1, List.getElem?_take_of_lt h2]
        replace hb2 : (c.regions g)[r2]? = some (b2, n2) := hb2
        rw [Cut.regions_get, hrs'] at hb2
        revert hb2
        generalize hq : baseRs[r2]? = q
        intro hb2
        cases q with
        | none => cases hb2
        | some q =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
          rw [← hb2.2]
          exact Coll.baseRs_pos r2 h2 q hq
      exact Coll.apart_sub (Coll.apart_base hpre hS hA hc hrt hx h2 hb2 hnw2 h0)
        (by omega) hlt
    · obtain ⟨hy, hyb, hyn⟩ := hblk r2 b2 n2 h2 hb2
      have hne' := hinj r r2 b n b2 n2 (by omega) h2 (fun h => hne h.symm) hb hb2
      have hyl := (how.2 _ hy).2.1
      have hylt := (hrt'.2.1.1.2.2 _ hyl).2.2.2.2.2
      have hap := ProverAsm.Bus.X64.BTree.apart_of_mem hrt'.2.1.1.2.1 hl hyl hne'
      have h1 := Coll.apart_sub (o := 0) (n := n) hap (by omega) hlt
      have h2' := ProverAsm.Bus.X64.BTree.apart_symm
        (Coll.apart_sub (o := 0) (n := n2) (ProverAsm.Bus.X64.BTree.apart_symm h1) (by omega) hylt)
      rw [← hyb]
      simpa only [BitVec.add_zero, BitVec.ofNat_eq_ofNat] using h2'
  · rw [← hxb]
    rcases (how.2 _ hx).2.2 i (by omega) with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- **A walk storing in `X` then calling `memmove` within `X`**, from a cut with `QI`. -/
theorem qi_call (hr : r.Ok rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S) {l : Label}
    {Pc : MachineData → Prop}
    (hspec : Spec (Kraken.label! l) Pc fun m m' ↦ UpToScratch Sc MemmovePost m m' ∧ m'.df = false)
    (hpc' : ∀ d : MachineData, MemmovePre Sc d → DataRule rt (CopyMem Sc d) d → Pc d)
    {A B : Cut2} (hrs : A.rs.take 11 = baseRs) (hlab : A.labels = labsIdx)
    {cj w : Nat} {ex : List HeapBlock} {k : Nat} {D : BitVec 64 → Prop} {xb L i : Nat}
    {f : Nat → Option Src} {E : List FNode → FNode → (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S A (QI rt r cj w ex k D xb L i f E) g st)
    {rX : Nat} (hrX : A.rs[rX]? = some (xb, 464)) (h11 : 11 ≤ rX)
    (hreg : ∀ ns nR nT v d0 X, Ctx rt r cj w ex k D ns nR nT v d0 g st.data → X ∈ ns →
      X.a = g xb → 0 < X.h → E ns X (gQ g) → ∀ q b m, 11 ≤ q → (A.regions g)[q]? = some (b, m) →
        ∃ y ∈ ns, y.a = b ∧ m ≤ y.size)
    {lv : List Leaf} {lf : Leaf} (hw : run code jt lcuts A.i A.S = some lv) (hlv : LeavesOf lv lf)
    {p : Nat} {ws : List (Nat × Sym × Nat)} {od os len : Nat}
    (hc : callSt A B l [] p rX ws rX od rX os len lf = true)
    (hv : ∀ q ∈ ws, ∀ j, q.2.1 = .var j → j < 96) (hws : ∀ q ∈ ws, q.1 + q.2.2 ≤ 464)
    (hod : od + len ≤ 464) (hos : os + len ≤ 464) (hlen : 0 < len) :
    Eventually (step1 Host.exe)
      (r.In S B (QI rt r cj w ex k D xb L i (cpF (stF f ws) (stF f ws) od os len) E)) st := by
  obtain ⟨ns, nR, nT, v, d0, X, hcx, hX, hXa, hXL, hiL, hL, hXh, hRX, hag, hmap, hE⟩ := hA.p
  simp only [callSt, Bool.and_eq_true] at hc
  have hcl := callLeaf_sound hc.1
  have hb := hcx.base.1
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hXsz : X.size = 464 := by
    unfold FNode.size; simp only [show X.h ≠ 0 by omega, ↓reduceIte]
  have hXf : (X.a, X.size) ∈ flatBlocks ns := node_mem_flat hX
  set nb := (g 31, 128 * r.prog.length) ::
    bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ (flatBlocks ns ++ ex) with hnb
  have hXnb : (X.a, X.size) ∈ nb := List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_append_left _ hXf))
  have hq : (A.regions g)[rX]? = some (g xb, 464) := by
    rw [Cut.regions_get, hrX]; rfl
  have hq' : (A.envAt r.k g st.data).regions[rX]? = some (X.a, 464) := by rw [hXa]; exact hq
  refine walk_one hr.1 hA hw hlv ?_ fun st1 ⟨hm, _, hpc⟩ => ?_
  · rw [hcl.stop]
    show (Host.addrOf (r.k + A.ret)).toBitVec = _
    rw [hcl.ret]
  rw [hcl.stop] at hpc
  -- the regions past the base ones and the leaf's writes: in the nodes' blocks
  have hext : ∀ q b m, 11 ≤ q → (A.regions g)[q]? = some (b, m) → ∀ i < m,
      InRegions (flatBlocks ns ++ ex) (b + BitVec.ofNat 64 i) := by
    intro q b m hq11 hbq i hi
    obtain ⟨y, hy, hya, hym⟩ := hreg ns nR nT v d0 X hcx hX hXa hXh hE q b m hq11 hbq
    have hyf : (y.a, y.size) ∈ flatBlocks ns := node_mem_flat hy
    refine ⟨(y.a, y.size), List.mem_append_left _ hyf, ?_⟩
    rw [← hya]
    exact held_in hrt (y := (y.a, y.size)) (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_left _ hyf))) (by simp only; omega)
  have hXnw : NoWrap X.a 464 := by
    obtain ⟨_, -, -, hnw', -⟩ := nb_block hrt hXnb
    rwa [hXsz] at hnw'
  have hlimX : ∀ a, InLim (A.envAt r.k g st.data) ((0, 0, fsz) :: wsLim rX ws) a →
      InLim (A.envAt r.k g st.data) [(0, 0, fsz)] a ∨ InRange X.a 464 a := by
    rintro a ⟨q, hqm, b, sz, hbq, h1, h2⟩
    rcases List.mem_cons.mp hqm with rfl | hqm
    · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩
    · obtain ⟨q', hq'm, rfl⟩ := List.mem_map.mp hqm
      simp only at hbq h1 h2
      rw [hq', Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      have hqb := hws q' hq'm
      exact .inr ((inRange_iff hXnw).mpr ⟨by omega, by omega⟩)
  have hXin : ∀ a, InRange X.a 464 a → InRegions (flatBlocks ns ++ ex) a := fun a h =>
    ⟨(X.a, X.size), List.mem_append_left _ hXf, by rw [hXsz]; exact h⟩
  have hlimR : ∀ a, InLim (A.envAt r.k g st.data) ((0, 0, fsz) :: wsLim rX ws) a →
      InLim (A.envAt r.k g st.data) [(0, 0, fsz)] a ∨ InRegions (flatBlocks ns ++ ex) a :=
    fun a h => (hlimX a h).imp id (hXin a)
  have hrdi : reg st1.data .rdi = g xb + BitVec.ofNat 64 od := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hcl.rdi]
    exact eval_ptr hq od
  have hrsi : reg st1.data .rsi = g xb + BitVec.ofNat 64 os := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hcl.rsi]
    exact eval_ptr hq os
  have hrdx : (reg st1.data .rdx).toNat = len := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hcl.rdx]
    show (BitVec.ofNat 64 len).toNat = len
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine (mem_call hr hS hSc hspec hA hb hrs hlab hext hm hpc hcl.rsp hcl.ww hlimR hq h11 hq hrdi
    hrsi hrdx hlen hod hos (fun hm' hdf => hpc' _ hm' hdf) hcl.ok hcl.cov hcl.len hcl.al hcl.bd
    (P' := QI rt r cj w ex k D xb L i (cpF (stF f ws) (stF f ws) od os len) E)
    fun d2 hb2 hso2 hby2 => ?_).mono fun st2 h => ⟨_, h⟩
  rw [gC_nil]
  -- memory: the leaf's, then the call's
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InLim (A.envAt r.k g st.data)
      ((0, 0, fsz) :: wsLim rX ws)) := hm.sameOutside_within hA.wf hcl.ww
  have hc0 : A.rs[0]? = some (17, fsz + 8) := by
    rw [← List.getElem?_take_of_lt (show 0 < 11 by decide), hrs]; rfl
  have hRall : ∀ a, (InLim (A.envAt r.k g st.data) ((0, 0, fsz) :: wsLim rX ws) a ∨
      scratchRet r.m0 S a ∨ InRange (g xb + BitVec.ofNat 64 od) len a) →
      scratchRet r.m0 S a ∨ InRange X.a 464 a := by
    intro a h
    rcases h with h | h | h
    · exact (hlimX a h).imp (Coll.lim0_scratch hr.2 hS hA hc0) id
    · exact .inl h
    · refine .inr ?_
      rw [hXa.symm] at h
      unfold NoWrap at hXnw
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at h
      exact (inRange_iff hXnw).mpr ⟨by omega, by omega⟩
  have hso : SameOutside st.data.dmem d2.dmem (fun a ↦ scratchRet r.m0 S a ∨ InRange X.a 464 a) :=
    fun a ha => (hso2 a fun h => ha (hRall a (.inr h))).trans (hs1 a fun h => ha (hRall a (.inl h)))
  -- the other nodes' blocks
  have hagO : ∀ m ∈ ns, m.a ≠ X.a → AgreeBlks [(m.a, m.size)] st.data.dmem d2.dmem := by
    intro m hm' hmX
    refine agree_other hr.2 hrt (W := [(X.a, X.size)]) (fun y hy => by
      rw [List.mem_singleton] at hy; subst hy; exact hXnb) hso
      (fun a h => h.imp id fun h => ⟨(X.a, X.size), List.mem_singleton_self _, by rw [hXsz]; exact h⟩)
      (b := (m.a, m.size)) (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_left _ (node_mem_flat hm')))) (fun h => ?_)
    rw [List.mem_singleton] at h
    exact hmX (congrArg Prod.fst h)
  -- `X`: the leaf's stores, then the copy
  have hmap1 : XMap g d0 st1.data.dmem X.a X.a (stF f ws) :=
    xmap_leaf hm hq' hmap hc.2 fun q hq j hj => ⟨hv q hq j hj, rfl⟩
  have hX2 : ∀ t < 464, ¬(od ≤ t ∧ t < od + len) →
      d2.dmem.get? (X.a + BitVec.ofNat 64 t) = st1.data.dmem.get? (X.a + BitVec.ofNat 64 t) := by
    intro t ht hn
    refine hso2 _ fun h => h.elim (fun h => ?_) fun h => hn ?_
    · obtain ⟨-, σ, -, -, -, -, ⟨-, how⟩, hnf, -⟩ := hrt
      exact live_off_stack hr.2 hnf (how _ hXnb).2.1 (i := t) (by rw [hXsz]; exact ht) h
    · rw [← hXa] at h
      unfold NoWrap at hXnw
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
  have hmap2 : XMap g d0 d2.dmem X.a X.a (cpF (stF f ws) (stF f ws) od os len) :=
    hmap1.copy hmap1 hos (fun t ht => by have := hby2 t ht; rwa [← hXa] at this) hX2
  refine ⟨ns, nR, nT, v, d0, X, hcx.withBase ⟨hb2, hcx.base.2⟩, hX, hXa, hXL, hiL, hL, hXh,
    hRX, fun m hm' hmX => ?_, hmap2, hE⟩
  intro y hy t ht
  rw [List.mem_singleton] at hy
  subst hy
  rw [hagO m hm' hmX _ (List.mem_singleton_self _) t ht]
  exact hag m hm' hmX _ (List.mem_singleton_self _) t ht

omit [Host] in
/-- **A child's address**: the word at `X`'s edge slot `e` (now) is its edge `e'` (in `d0`). -/
theorem edge_load [Kraken.Labels] {env : Env} {rX : Nat} {X : FNode} {g : Nat → BitVec 64}
    {d0 : DataMem} {f : Nat → Option Src} (hb : env.regions[rX]? = some (X.a, 464))
    (hmap : XMap g d0 env.mem0 X.a X.a f) (hat : X.At d0) (hh : 0 < X.h) {e e' : Nat}
    (he' : e' < X.edges.length) (he : 368 + 8 * e + 8 ≤ 464)
    (hf : ∀ t < 8, f (368 + 8 * e + t) = some (.old (368 + 8 * e' + t))) :
    (Sym.load rX (368 + 8 * e) 8).eval env = X.edges[e'] := by
  have hu := usize_xmap hmap he hf ((hat.2.2.2.2.2.2 hh).2 e' he')
  show env.load rX (368 + 8 * e) 8 = _
  rw [load_usize hb hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A walk storing in `X` to a cut with new regions**, `X`'s children (`σch`), from a cut with
`QI`: the cut's regions past the base ones held blocks, distinct (`hfr`). -/
theorem qi_leaf (hr : r.Ok rt S) (hS : fsz ≤ S) {A B : Cut2} (hrs : A.rs.take 11 = baseRs)
    (hlab : A.labels = labsIdx)
    {cj w : Nat} {ex : List HeapBlock} {k : Nat} {D : BitVec 64 → Prop} {xb L i : Nat}
    {f : Nat → Option Src} {E : List FNode → FNode → (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S A (QI rt r cj w ex k D xb L i f E) g st)
    {rX : Nat} (hrX : A.rs[rX]? = some (xb, 464)) (hxb : xb < 101)
    {lv : List Leaf} {lf : Leaf} (hw : run code jt lcuts A.i A.S = some lv) (hlv : LeavesOf lv lf)
    {p rB e0 cnt : Nat}
    {ws : List (Nat × Sym × Nat)} (hc : atSt A B (σch rX e0 cnt) p rX ws lf = true)
    (hv : ∀ q ∈ ws, ∀ j, q.2.1 = .var j → j < 96) (hws : ∀ q ∈ ws, q.1 + q.2.2 ≤ 368)
    (h11 : 11 ≤ p) (hrB : B.rs[rB]? = some (xb, 464)) (hBal : B.aliases = chAl rB p e0 cnt)
    (hbd : B.bounds = []) (he0 : 368 + 8 * (e0 + cnt) ≤ 464)
    (hbase : ∀ j < 11, (B.regions (gOf (σch rX e0 cnt) (A.envAt r.k g st.data)))[j]? =
      (A.regions g)[j]?)
    (hborn : ∀ q, p ≤ q → q < B.rs.length → q ∈ B.born)
    (hfr : ∀ ns nR nT v d0 X, Ctx rt r cj w ex k D ns nR nT v d0 g st.data → X ∈ ns →
      X.a = g xb → 0 < X.h → X.vals.length = L → nR.h + 1 = X.h →
      XMap g d0 st.data.dmem X.a X.a f → E ns X (gQ g) →
      ∃ blk : Nat → HeapBlock,
        (∀ q b m, 11 ≤ q → (B.regions (gOf (σch rX e0 cnt) (A.envAt r.k g st.data)))[q]? =
          some (b, m) → blk q ∈ flatBlocks ns ∧ (blk q).1 = b ∧ m ≤ (blk q).2) ∧
        (∀ q1 q2 b1 m1 b2 m2, 11 ≤ q1 → 11 ≤ q2 → q1 ≠ q2 →
          (B.regions (gOf (σch rX e0 cnt) (A.envAt r.k g st.data)))[q1]? = some (b1, m1) →
          (B.regions (gOf (σch rX e0 cnt) (A.envAt r.k g st.data)))[q2]? = some (b2, m2) →
          blk q1 ≠ blk q2))
    (hBch : ∀ j < cnt, B.rs[p + j]? = some (101 + j, 368)) (hAd : A.dirty = dirty0) :
    Eventually (step1 Host.exe) (r.In S B (QI rt r cj w ex k D xb L i (stF f ws) E)) st := by
  obtain ⟨ns, nR, nT, v, d0, X, hcx, hX, hXa, hXL, hiL, hL, hXh, hRX, hag, hmap, hE⟩ := hA.p
  simp only [atSt, Bool.and_eq_true] at hc
  have hal := atLeaf_sound hc.1
  have hb := hcx.base.1
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hXsz : X.size = 464 := by
    unfold FNode.size; simp only [show X.h ≠ 0 by omega, ↓reduceIte]
  have hXf : (X.a, X.size) ∈ flatBlocks ns := node_mem_flat hX
  set nb := (g 31, 128 * r.prog.length) ::
    bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ (flatBlocks ns ++ ex) with hnb
  have hflat : ∀ y ∈ flatBlocks ns, y ∈ nb := fun y hy =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy))
  have hXnb : (X.a, X.size) ∈ nb := hflat _ hXf
  have hXnw : NoWrap X.a 464 := by
    obtain ⟨_, -, -, hnw', -⟩ := nb_block hrt hXnb
    rwa [hXsz] at hnw'
  have hq : (A.regions g)[rX]? = some (g xb, 464) := by
    rw [Cut.regions_get, hrX]; rfl
  have hq' : (A.envAt r.k g st.data).regions[rX]? = some (X.a, 464) := by rw [hXa]; exact hq
  have hc0 : A.rs[0]? = some (17, fsz + 8) := by
    rw [← List.getElem?_take_of_lt (show 0 < 11 by decide), hrs]; rfl
  have hbaseA : Coll.BaseOk A = true := by
    simp only [Coll.BaseOk, Bool.and_eq_true, beq_iff_eq]; exact ⟨hrs, hlab⟩
  obtain ⟨blk, hblk, hinj⟩ := hfr ns nR nT v d0 X hcx hX hXa hXh hXL hRX hmap hE
  refine walk_one hr.1 hA hw hlv (by rw [hal.stop]; trivial) fun st' ⟨hm, _, hpc⟩ => ?_
  rw [hal.stop] at hpc
  let env := A.envAt r.k g st.data
  let g' := gOf (σch rX e0 cnt) env
  have hg' : ∀ j < 101, g' j = g j := fun j hj => Coll.gOf_none (σch_low rX e0 cnt j hj)
  have hww := writesWithin_of_edgeOk2 hal.ok
  have hs1 : SameOutside st.data.dmem st'.data.dmem (InLim env ((0, 0, fsz) :: wsLim rX ws)) :=
    hm.sameOutside_within hA.wf hww
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  -- the leaf's writes: the frame and `X`'s block
  have hlimW : ∀ a, InLim env (wsLim rX ws) a → InRange X.a 464 a := by
    rintro a ⟨q, hqm, b, sz, hbq, h1, h2⟩
    obtain ⟨q', hq'm, rfl⟩ := List.mem_map.mp hqm
    simp only at hbq h1 h2
    rw [hq', Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    have hqb := hws q' hq'm
    exact (inRange_iff hXnw).mpr ⟨by omega, by omega⟩
  have hlimX : ∀ a, InLim env ((0, 0, fsz) :: wsLim rX ws) a →
      scratchRet r.m0 S a ∨ InRange X.a 464 a := by
    rintro a ⟨q, hqm, hrest⟩
    rcases List.mem_cons.mp hqm with rfl | hqm
    · exact .inl (Coll.lim0_scratch hr.2 hS hA hc0 ⟨_, List.mem_singleton_self _, hrest⟩)
    · exact .inr (hlimW a ⟨q, hqm, hrest⟩)
  have hrt' := Coll.RtIn.write hr.2 hrt hs1 hk hm.df fun a h => (hlimX a h).imp id fun h =>
    ⟨(X.a, X.size), hXnb, by rw [hXsz]; exact h⟩
  have hagO : ∀ m ∈ ns, m.a ≠ X.a → AgreeBlks [(m.a, m.size)] st.data.dmem st'.data.dmem := by
    intro m hm' hmX
    refine agree_other hr.2 hrt (W := [(X.a, X.size)]) (fun y hy => by
      rw [List.mem_singleton] at hy; subst hy; exact hXnb) hs1
      (fun a h => (hlimX a h).imp id fun h => ⟨(X.a, X.size), List.mem_singleton_self _,
        by rw [hXsz]; exact h⟩)
      (b := (m.a, m.size)) (hflat _ (node_mem_flat hm')) (fun h => ?_)
    rw [List.mem_singleton] at h
    exact hmX (congrArg Prod.fst h)
  have hagB : AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) st.data.dmem
      st'.data.dmem := by
    intro b hb' t ht
    have hrt0 := hrt
    obtain ⟨-, σ, -, -, -, -, ⟨hnd, -⟩, -, -⟩ := hrt0
    refine agree_other hr.2 hrt (W := [(X.a, X.size)]) (fun y hy => by
      rw [List.mem_singleton] at hy; subst hy; exact hXnb) hs1
      (fun a h => (hlimX a h).imp id fun h => ⟨(X.a, X.size), List.mem_singleton_self _,
        by rw [hXsz]; exact h⟩) (b := b) (List.mem_append_left _ hb') (fun hbW => ?_) b
      (List.mem_singleton_self _) t ht
    rw [List.mem_singleton] at hbW
    exact (List.nodup_append.mp hnd).2.2 b hb' _ (List.mem_append_left _ hXf) hbW
  have hb' := blkG_of hb hagB hrt'
  -- `X`'s map
  have hmap' : XMap g d0 st'.data.dmem X.a X.a (stF f ws) :=
    xmap_leaf hm hq' hmap hc.2 fun q hq j hj => ⟨hv q hq j hj, rfl⟩
  refine .done _ ⟨g', hA.next (B := B) hm hpc hal.ok ?_ ?_ (by rw [hbd]; nofun) ?_
    (QI.ghosts hxb (g := g) (fun j hj => hg' j hj) ⟨ns, nR, nT, v, d0, X,
      hcx.withBase ⟨hb', hcx.base.2⟩, hX, hXa, hXL, hiL, hL, hXh, hRX, fun m hm' hmX =>
        ?_, hmap', hE⟩)⟩
  · exact fresh_many hr.2 hS hA hbaseA h11 hbase hrt blk (fun q b m hq11 hbq =>
      let h := hblk q b m hq11 hbq; ⟨hflat _ h.1, h.2⟩) hinj hborn (hm.kept_ro hA.wf)
  · -- the children's aliases: `X`'s edge slots, which the leaf kept
    rw [hBal]
    intro q hq
    obtain ⟨j, hj, rfl⟩ := mem_chAl hq
    have hbB : (B.envAt r.k g' st'.data).regions[rB]? = some (X.a, 464) := by
      show (B.regions g')[rB]? = _
      rw [Cut.regions_get, hrB]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      rw [hg' xb hxb, hXa]
    have hbj : (B.envAt r.k g' st'.data).regions[p + j]? = some (g' (101 + j), 368) := by
      show (B.regions g')[p + j]? = _
      rw [Cut.regions_get, hBch j hj]; rfl
    have hgj : g' (101 + j) = env.load rX (368 + 8 * (e0 + j)) 8 := by
      show (sv (σch rX e0 cnt) (101 + j)).eval env = _
      simp only [sv, σch_at rX e0 cnt j hj, Option.getD_some]
      rfl
    show (B.envAt r.k g' st'.data).load rB (368 + 8 * (e0 + j)) 8 =
      (B.envAt r.k g' st'.data).base (p + j) + BitVec.ofInt 64 0
    rw [Env.base_eq hbj, BitVec.ofInt_ofNat, BitVec.add_zero, hgj]
    unfold Env.load
    rw [Env.base_eq hbB, Env.base_eq hq']
    congr 2
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    show (st'.data.dmem.get? _).getD 0 = (st.data.dmem.get? _).getD 0
    rw [hm.mem rX X.a 464 hq' _ (by omega)]
    unfold memByte
    have hon := onlyIn_spec (show onlyIn lf.S rX 464 _ = true from by
      simp only [storesOk, Bool.and_eq_true] at hc; exact hc.2.2) (368 + 8 * (e0 + j) + t) (by omega)
    rcases hon with ⟨q', hq', h1, h2⟩ | hnone
    · obtain ⟨q'', hq'', rfl⟩ := List.mem_map.mp hq'
      have := hws q'' hq''
      simp only at h1 h2
      omega
    · rw [hnone]; rfl
  · -- the leaf's writes: the frame, `X`'s block (the heap)
    intro a h
    rcases h with h | h
    · obtain ⟨q, hqm, hrest⟩ := h
      have hcq := List.all_eq_true.mp hal.cov q hqm
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcq
      rcases hcq with hcq | hq11
      · exact .inl (covered_spec (g' := g') (fun _ _ => rfl) hcq ⟨q, List.mem_singleton_self _, hrest⟩)
      · rcases List.mem_append.mp hqm with hqd | hql
        · rw [hAd] at hqd
          simp only [dirty0, List.mem_cons, List.not_mem_nil, or_false] at hqd
          rcases hqd with rfl | rfl <;> simp at hq11
        · rcases List.mem_cons.mp hql with rfl | hql'
          · simp at hq11
          · obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange hXnw (hlimW a ⟨q, hql', hrest⟩)
            have hrt0 := hrt
            obtain ⟨-, σ, -, -, -, -, ⟨-, how⟩, -, -⟩ := hrt0
            exact .inr ((how _ hXnb).2.2 t (by rw [hXsz]; exact ht))
    · exact .inr h
  · intro y hy t ht
    rw [List.mem_singleton] at hy
    subst hy
    rw [hagO m hm' hmX _ (List.mem_singleton_self _) t ht]
    exact hag m hm' hmX _ (List.mem_singleton_self _) t ht

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
