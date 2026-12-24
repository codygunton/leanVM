module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepCore
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.InsNodes

/-!
# A level of the climb: the insert's last walk

From a cut with `QI` (`X` ready for the middle entry's key and the right half `R` at `i + 1`, its
children from edge `i + 2` on regions `r0 …`, each the word at its edge, an alias), the walk writes
the key, the edge, the length, `R`'s and the children's `parent` and `parent_idx` (`insEnd`).
`ins_final`: every node of `insCfg` is in memory after it, the function holds its blocks, and its
writes are the frame's and the nodes'.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeOn)

set_option Elab.async false

@[expose] public section

/-- The ranges of `X` the insert's last walk writes: the key, the edge, the length. -/
def insRs (i : Nat) : List (Nat × Nat) := [(8 + 8 * i, 16 + 8 * i), (376 + 8 * i, 384 + 8 * i), (362, 364)]

/-- The entry the insert adds: the middle entry's key, capacity, buffer, length. -/
def eOf (g : Nat → BitVec 64) : Nat × Nat × Nat × Nat :=
  ((g 94).toNat, (g 91).toNat, (g 92).toNat, (g 93).toNat)

/-- The insert's last walk's writes. -/
def insLim (rX rR r0 cnt : Nat) : List (Nat × Nat × Nat) :=
  [(0, 0, fsz), (rX, 0, 464), (rR, 0, 368)] ++ kidsLim r0 cnt

theorem dropF_some {f : Nat → Option Src} {rs : List (Nat × Nat)} {t : Nat} {s : Src}
    (h : dropF f rs t = some s) : f t = some s := by
  unfold dropF at h; split at h
  · cases h
  · exact h

/-- The bytes a leaf kept in a node's region: the map less the ranges it wrote. -/
theorem xmap_keep [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {rX : Nat} {b a : BitVec 64} {g : Nat → BitVec 64} {d0 : DataMem} {f : Nat → Option Src}
    (hb : env.regions[rX]? = some (b, 464)) (hX : XMap g d0 env.mem0 a b f)
    {rs : List (Nat × Nat)} (hon : onlyIn Sy rX 464 rs = true) :
    XMap g d0 m.dmem a b (dropF f rs) := by
  intro t ht s hs
  unfold dropF at hs
  split at hs
  · cases hs
  · rename_i hin
    rcases onlyIn_spec hon t ht with ⟨q, hq, h1, h2⟩ | hn
    · exact absurd (List.any_eq_true.mpr ⟨q, hq, by simp [h1, h2]⟩) hin
    · rw [byte_kept hm hb ht hn]; exact hX t ht s hs

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData}

/-- **A held block's byte, kept** across changes on the stack, in the blocks `W` and in `Z`. -/
theorem agree_bytes (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {nb W : List HeapBlock}
    {d : MachineData} {d' : DataMem} (h : RtIn rt σ0 m0 nb d) (hW : ∀ w ∈ W, w ∈ nb)
    {R Z : BitVec 64 → Prop} (hs : SameOutside d.dmem d' R)
    (hR : ∀ a, R a → scratchRet m0 S a ∨ InRegions W a ∨ Z a) {y : HeapBlock} (hy : y ∈ nb)
    (hyW : y ∉ W) {t : Nat} (ht : t < y.2) (hz : ¬Z (y.1 + BitVec.ofNat 64 t)) :
    d'.get? (y.1 + BitVec.ofNat 64 t) = d.dmem.get? (y.1 + BitVec.ofNat 64 t) := by
  obtain ⟨-, σ, hrt, -, -, -, ⟨-, how⟩, hnf, -⟩ := h
  have hl := (how y hy).2.1
  refine hs _ fun ha => ?_
  rcases hR _ ha with h | ⟨w, hw, hin⟩ | h
  · exact live_off_stack hpre hnf hl ht h
  · have hwl := (how w (hW w hw)).2.1
    have hne : y ≠ w := fun he => hyW (he ▸ hw)
    exact not_inRange_of_apart (hrt.2.1.1.2.2 y hl).2.1 (hrt.2.1.1.2.2 w hwl).2.1
      (ProverAsm.Bus.X64.BTree.apart_of_mem hrt.2.1.1.2.1 hl hwl hne) ht hin
  · exact hz h

end

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **The insert's last walk's leaf**: the nodes of `insCfg` in memory, the function's blocks. -/
theorem ins_final (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2} (hrs : A.rs.take 11 = baseRs)
    {cj w : Nat} {ex : List HeapBlock} {k : Nat} {D : BitVec 64 → Prop} {xb L i : Nat}
    {f : Nat → Option Src} {E : List FNode → FNode → (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S A (QI rt r cj w ex k D xb L i f E) g st)
    {rX rR r0 : Nat} (hrX : A.rs[rX]? = some (xb, 464)) (hrR : A.rs[rR]? = some (95, 368))
    (hrc : ∀ j < L - i, A.rs[r0 + j]? = some (101 + j, 368))
    (hal : A.aliases = chAl rX r0 (i + 2) (L - i)) (hxb : xb < 101)
    (hins : insOk (dropF f (insRs i)) i L = true)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt r.k g st.data) Sy st'.data)
    (hww : writesWithin Sy (insLim rX rR r0 (L - i)) = true)
    (hend : insEnd Sy rX rR r0 i L = true) :
    ∃ ns nR nT v d0 X, Ctx rt r cj w ex k D ns nR nT v d0 g st.data ∧ X ∈ ns ∧ X.a = g xb ∧
      X.vals.length = L ∧ i ≤ L ∧ L < 11 ∧ 0 < X.h ∧ nR.h + 1 = X.h ∧ E ns X (gLow g) ∧
      (∀ m ∈ insCfg ns X i (eOf g) nR.a, m.At st'.data.dmem) ∧
      BlkG rt r cj (flatBlocks ns ++ ex) g st'.data ∧
      (∀ a, InLim (A.envAt r.k g st.data) (insLim rX rR r0 (L - i)) a →
        scratchRet r.m0 S a ∨ InRegions (flatBlocks ns) a) := by
  obtain ⟨ns, nR, nT, v, d0, X, hcx, hX, hXa, hXL, hiL, hL, hXh, hRX, hag, hmap, hE⟩ := hA.p
  let env := A.envAt r.k g st.data
  have hb := hcx.base.1
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hl := hcx.links
  set nb := (g 31, 128 * r.prog.length) ::
    bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ (flatBlocks ns ++ ex) with hnb
  have hflat : ∀ y ∈ flatBlocks ns, y ∈ nb := fun y hy =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy))
  have hnode : ∀ y ∈ ns, (y.a, y.size) ∈ nb := fun y hy => hflat _ (node_mem_flat hy)
  have hnw : ∀ y ∈ ns, NoWrap y.a y.size := fun y hy => (nb_block hrt (hnode y hy)).2.2.2.1
  have hXsz : X.size = 464 := by
    unfold FNode.size; simp only [show X.h ≠ 0 by omega, ↓reduceIte]
  have hsz := fun (y : FNode) => y.size_ge
  have hXnw : NoWrap X.a 464 := hXsz ▸ hnw X hX
  have hRa := hcx.hRa
  have hRXa : nR.a ≠ X.a := fun he => by rw [hl.eq_of_a hcx.hR hX he] at hRX; omega
  -- the regions
  have hregX : env.regions[rX]? = some (X.a, 464) := by
    show (A.regions g)[rX]? = _; rw [Cut.regions_get, hrX, hXa]; rfl
  have hregR : env.regions[rR]? = some (nR.a, 368) := by
    show (A.regions g)[rR]? = _; rw [Cut.regions_get, hrR, hRa]; rfl
  -- the children past `i`: their regions, from the aliases
  have hedl : X.edges.length = L + 1 := by
    rw [((hcx.at0 X hX).2.2.2.2.2.2 hXh).1, hXL]
  choose c hc hca hcp hcpi hch using fun j (hj : j < L - i) =>
    hl.down X hX (i + 1 + j) (by rw [hedl]; omega)
  have hregc : ∀ j (hj : j < L - i), env.regions[r0 + j]? = some ((c j hj).a, 368) := by
    intro j hj
    have hal' : env.base (r0 + j) = env.load rX (368 + 8 * (i + 2 + j)) 8 := by
      have := hA.m.aliases _ (r0 + j) 0 (by
        show (A.aliases).lookup _ = _
        rw [hal]; exact lookup_chAl rX r0 (i + 2) (L - i) j hj)
      rw [show (Sym.load rX (368 + 8 * (i + 2 + j)) 8).eval env = env.load rX _ 8 from rfl] at this
      rw [this, BitVec.ofInt_ofNat, BitVec.add_zero]
    have hld : env.load rX (368 + 8 * (i + 2 + j)) 8 = X.edges[i + 1 + j]'(by rw [hedl]; omega) :=
      edge_load (e := i + 2 + j) hregX hmap (hcx.at0 X hX) hXh (by rw [hedl]; omega) (by omega)
        fun t ht => by
          simp only [insOk, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1] at hins
          have := winOk_spec (hins.1.1.1.1.1.1.1.1.2 (i + 1 + j) ⟨by omega, by omega⟩) t ht
          rw [show 368 + 8 * (i + 1 + j + 1) = 368 + 8 * (i + 2 + j) by omega] at this
          exact dropF_some this
    show (A.regions g)[r0 + j]? = _
    rw [Cut.regions_get, hrc j hj]
    have hb' : (A.regions g)[r0 + j]? = some (g (101 + j), 368) := by
      rw [Cut.regions_get, hrc j hj]; rfl
    have := Env.base_eq (env := env) hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    rw [← this, hal', hld, hca j hj]
  sorry

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
