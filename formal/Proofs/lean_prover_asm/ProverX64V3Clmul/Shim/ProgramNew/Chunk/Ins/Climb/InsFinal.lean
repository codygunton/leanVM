module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepCore
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.ChkI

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
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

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


theorem kidsAt_spec {S : SState} {rx r0 pi0 count : Nat} (h : kidsAt S rx r0 pi0 count = true) :
    ∀ j < count, wordsAt S (r0 + j) 0 (.ptr rx 0) 8 = true ∧
      wordsAt S (r0 + j) 360 (.lit (pi0 + j)) 2 = true ∧
      onlyIn S (r0 + j) 368 [(0, 8), (360, 362)] = true := fun j hj => by
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- A region's pointer: its base. -/
theorem ptr_eval [Kraken.Labels] {env : Env} {q : Nat} {b : BitVec 64} {n : Nat}
    (h : env.regions[q]? = some (b, n)) : (Sym.ptr q 0).eval env = b := by
  show env.base q + BitVec.ofInt 64 0 = _
  rw [Env.base_eq h]
  exact BitVec.add_zero _

/-- A byte of a region the leaf wrote only in `rs`: the cut's, outside `rs`. -/
theorem byte_only [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {q : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[q]? = some (b, n))
    {rs : List (Nat × Nat)} (hon : onlyIn Sy q n rs = true) {t : Nat} (ht : t < n) :
    (∃ x ∈ rs, x.1 ≤ t ∧ t < x.2) ∨
      m.dmem.get? (b + BitVec.ofNat 64 t) = env.mem0.get? (b + BitVec.ofNat 64 t) :=
  (onlyIn_spec hon t ht).imp_right fun h => byte_kept hm hb ht h

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData}

/-- **A held block's byte, kept** across changes on the stack, in the blocks `W` and in `Z`. -/
theorem agree_bytes (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {nb W : List HeapBlock}
    {d : MachineData} {d' : DataMem} (h : RtIn Tb rt σ0 m0 nb d) (hW : ∀ w ∈ W, w ∈ nb)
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
    {ns : List FNode} {nR nT : FNode} {v : Nat × Nat × Nat × Nat} {d0 : DataMem} {X : FNode}
    (hQ : Ctx rt r cj w ex k D ns nR nT v d0 g st.data ∧ X ∈ ns ∧ X.a = g xb ∧
      X.vals.length = L ∧ i ≤ L ∧ L < 11 ∧ 0 < X.h ∧ nR.h + 1 = X.h ∧
      (∀ m ∈ ns, m.a ≠ X.a → AgreeBlks [(m.a, m.size)] d0 st.data.dmem) ∧
      XMap g d0 st.data.dmem X.a X.a f ∧ E ns X (gQ g))
    {rX rR r0 : Nat} (hrX : A.rs[rX]? = some (xb, 464)) (hrR : A.rs[rR]? = some (95, 368))
    (hrc : ∀ j < L - i, A.rs[r0 + j]? = some (101 + j, 368))
    (hal : A.aliases = chAl rX r0 (i + 2) (L - i))
    (hins : insOk (dropF f (insRs i)) i L = true)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt r.k g st.data) Sy st'.data)
    (hww : writesWithin Sy (insLim rX rR r0 (L - i)) = true)
    (hend : insEnd Sy rX rR r0 i L = true) :
    (∀ m ∈ insCfg ns X i (eOf g) nR.a, m.At st'.data.dmem) ∧
      BlkG rt r cj (flatBlocks ns ++ ex) g st'.data ∧
      (∀ a, InLim (A.envAt r.k g st.data) (insLim rX rR r0 (L - i)) a →
        InLim (A.envAt r.k g st.data) [(0, 0, fsz)] a ∨ InRegions (flatBlocks ns) a) := by
  obtain ⟨hcx, hX, hXa, hXL, hiL, hL, hXh, hRX, hag, hmap, -⟩ := hQ
  let env := A.envAt r.k g st.data
  have hb := hcx.base.1
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hl := hcx.links
  set nb := (g 31, 128 * r.prog.length) ::
    bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ (flatBlocks ns ++ ex) with hnb
  have hflat : ∀ y ∈ flatBlocks ns, y ∈ nb := fun y hy =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy))
  have hnode : ∀ y ∈ ns, (y.a, y.size) ∈ nb := fun y hy => hflat _ (node_mem_flat hy)
  have hnw : ∀ y ∈ ns, NoWrap y.a y.size := fun y hy => by
    obtain ⟨_, -, -, hnw', -⟩ := nb_block hrt (hnode y hy)
    exact hnw'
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
          have := winOk_spec (hins.1.1.1.1.1.2 (i + 1 + j) ⟨by omega, by omega⟩) t ht
          rw [show 368 + 8 * (i + 1 + j + 1) = 368 + 8 * (i + 2 + j) by omega] at this
          exact dropF_some this
    show (A.regions g)[r0 + j]? = _
    rw [Cut.regions_get, hrc j hj]
    have hb' : (A.regions g)[r0 + j]? = some (g (101 + j), 368) := by
      rw [Cut.regions_get, hrc j hj]; rfl
    have := Env.base_eq (env := env) hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    rw [← this, hal', hld, hca j hj]
  -- the blocks
  have hR := hcx.hR
  have hrt0 := hrt
  obtain ⟨-, σ, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -⟩ := hrt0
  have hlive : ∀ y ∈ nb, y ∈ σ.live := fun y hy => (how y hy).2.1
  have hap : ∀ y ∈ nb, ∀ z ∈ nb, y ≠ z → Apart y.1 y.2 z.1 z.2 := fun y hy z hz hne =>
    ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 (hlive y hy) (hlive z hz) hne
  have hc0 : A.rs[0]? = some (17, fsz + 8) := by
    rw [← List.getElem?_take_of_lt (show 0 < 11 by decide), hrs]; rfl
  have hX0 : X.a ≠ 0 := hl.ne0 X hX
  have hcX : ∀ j (hj : j < L - i), (c j hj).a ≠ X.a := fun j hj he => by
    have := hl.eq_of_a (hc j hj) hX he
    have h1 := hch j hj
    rw [this] at h1
    omega
  have hcR : ∀ j (hj : j < L - i), (c j hj).a ≠ nR.a := fun j hj he => by
    have := hl.eq_of_a (hc j hj) hR he
    have h1 := hcp j hj
    rw [this, hcx.hRp] at h1
    exact hX0 h1.symm
  have hcinj : ∀ j1 (h1 : j1 < L - i) j2 (h2 : j2 < L - i), (c j1 h1).a = (c j2 h2).a → j1 = j2 :=
    fun j1 h1 j2 h2 he => by
      have := congrArg FNode.pi (hl.eq_of_a (hc j1 h1) (hc j2 h2) he)
      rw [hcpi, hcpi] at this
      omega
  -- the leaf's writes: the frame, or a region at a node's base (`X`, `R`, a child)
  have hcls : ∀ a, InLim env (insLim rX rR r0 (L - i)) a → InLim env [(0, 0, fsz)] a ∨
      ∃ y ∈ ns, ∃ sz, sz ≤ y.size ∧ y.a.toNat ≤ a.toNat ∧ a.toNat < y.a.toNat + sz ∧
        ((y = X ∧ sz = 464) ∨ (y = nR ∧ sz = 368) ∨ ∃ j hj, y = c j hj ∧ sz = 368) := by
    rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [insLim, kidsLim, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl) | ⟨j, hj, rfl⟩
    · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
    · rw [hregX, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr ⟨X, hX, 464, by omega, by simp only at h1; omega, by simp only at h2; omega,
        .inl ⟨rfl, rfl⟩⟩
    · rw [hregR, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr ⟨nR, hR, 368, nR.size_ge, by simp only at h1; omega, by simp only at h2; omega,
        .inr (.inl ⟨rfl, rfl⟩)⟩
    · rw [hregc j hj, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr ⟨c j hj, hc j hj, 368, (c j hj).size_ge, by simp only at h1; omega,
        by simp only at h2; omega, .inr (.inr ⟨j, hj, rfl, rfl⟩)⟩
  have hs1 : SameOutside st.data.dmem st'.data.dmem (InLim env (insLim rX rR r0 (L - i))) :=
    hm.sameOutside_within hA.wf hww
  have hRW : ∀ a, InLim env (insLim rX rR r0 (L - i)) a →
      scratchRet r.m0 S a ∨ InRegions (flatBlocks ns) a := by
    intro a h
    rcases hcls a h with h | ⟨y, hy, sz, hsz, h1, h2, -⟩
    · exact .inl (Coll.lim0_scratch hr.2 hS hA hc0 h)
    · refine .inr ⟨(y.a, y.size), node_mem_flat hy, ?_⟩
      rw [inRange_iff (hnw y hy)]
      exact ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left hsz _)⟩
  -- a node's byte after the leaf: kept, or the leaf's in `X`'s, `R`'s or a child's region
  have hbyte : ∀ y ∈ ns, ∀ t < y.size,
      st'.data.dmem.get? (y.a + BitVec.ofNat 64 t) = st.data.dmem.get? (y.a + BitVec.ofNat 64 t) ∨
      (y = X ∧ t < 464) ∨ (y = nR ∧ t < 368 ∧ st'.data.dmem.get? (y.a + BitVec.ofNat 64 t) =
        memByte env Sy.mem rR nR.a t) ∨
      ∃ j hj, y = c j hj ∧ t < 368 ∧ st'.data.dmem.get? (y.a + BitVec.ofNat 64 t) =
        memByte env Sy.mem (r0 + j) (c j hj).a t := by
    intro y hy t ht
    by_cases hin : InLim env (insLim rX rR r0 (L - i)) (y.a + BitVec.ofNat 64 t)
    · have hyt : (y.a + BitVec.ofNat 64 t).toNat = y.a.toNat + t :=
        toNat_add_ofNat _ _ (by have := hnw y hy; unfold NoWrap at this; omega)
      rcases hcls _ hin with hf | ⟨z, hz, sz, hsz, h1, h2, hw⟩
      · exact absurd (Coll.lim0_scratch hr.2 hS hA hc0 hf)
          (live_off_stack hr.2 hnf (hlive _ (hnode y hy)) ht)
      · by_cases hzy : z = y
        · subst hzy
          rw [hyt] at h1 h2
          rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
          · exact .inr (.inl ⟨rfl, by omega⟩)
          · exact .inr (.inr (.inl ⟨rfl, by omega, hm.mem rR _ 368 hregR t (by omega)⟩))
          · exact .inr (.inr (.inr ⟨j, hj, rfl, by omega, hm.mem _ _ 368 (hregc j hj) t (by omega)⟩))
        · have hne : (y.a, y.size) ≠ (z.a, z.size) := fun he =>
            hzy (hl.eq_of_a hz hy (congrArg Prod.fst he).symm)
          refine absurd ?_ (not_inRange_of_apart (hnw y hy) (hnw z hz)
            (hap _ (hnode y hy) _ (hnode z hz) hne) ht)
          rw [inRange_iff (hnw z hz)]
          exact ⟨h1, by omega⟩
    · exact .inl (hs1 _ hin)
  -- the insert's end
  simp only [insEnd, Bool.and_eq_true] at hend
  obtain ⟨⟨⟨⟨⟨hkey, hedge⟩, hlen⟩, honX⟩, hkR⟩, hkc⟩ := hend
  have hkR0 := kidsAt_spec hkR 0 (by omega)
  simp only [Nat.add_zero] at hkR0
  have hp0 : ∀ {q : Nat} {b : BitVec 64} {n : Nat}, env.regions[q]? = some (b, n) → 8 ≤ n →
      wordsAt Sy q 0 (.ptr rX 0) 8 = true → UsizeAt st'.data.dmem b X.a.toNat := fun hb hn hw => by
    have := usize_wrote hm hb (o := 0) (by omega) hw
    rw [ptr_eval hregX] at this
    simpa only [off, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using this
  -- `R`'s and the moved children's other bytes, kept
  have hkeep2 : ∀ y ∈ ns, ∀ {q : Nat}, env.regions[q]? = some (y.a, 368) →
      onlyIn Sy q 368 [(0, 8), (360, 362)] = true → ∀ t < 368,
      st'.data.dmem.get? (y.a + BitVec.ofNat 64 t) = memByte env Sy.mem q y.a t →
      (t < 8 ∨ (360 ≤ t ∧ t < 362)) ∨
        st'.data.dmem.get? (y.a + BitVec.ofNat 64 t) = st.data.dmem.get? (y.a + BitVec.ofNat 64 t) :=
    fun y hy q hb hon t ht he => by
      rcases byte_only hm hb hon ht with ⟨x, hx, h1, h2⟩ | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .inl (.inl h2)
        · exact .inl (.inr ⟨h1, h2⟩)
      · exact .inr h
  have hnodes := ins_nodes hl hcx.at0 hX hR hRXa hXL hiL hL hXh hag (d' := st'.data.dmem)
    (xmap_keep hm hregX hmap honX) hins
    (by have := usize_wrote hm hregX (by omega) hkey; exact this)
    (word2_wrote hm hregX (by omega) (by omega) hlen)
    (by have := usize_wrote hm hregX (by omega) hedge; rwa [ptr_eval hregR] at this)
    hcx.mid.1 hcx.mid.2.1
    (fun t ht => by
      rcases hbyte nR hR t ht with h | ⟨rfl, -⟩ | ⟨-, ht', he⟩ | ⟨j, hj, he, -⟩
      · exact .inr h
      · exact absurd rfl hRXa
      · exact hkeep2 nR hR hregR hkR0.2.2 t ht' he
      · exact absurd (congrArg FNode.a he).symm (hcR j hj))
    (hp0 hregR (by omega) hkR0.1) (word2_wrote hm hregR (by omega) (by omega) hkR0.2.1)
    (fun c' hc' hc'p hc'pi => by
      obtain ⟨m', hm', hm'a, -, hm'e⟩ := hl.up c' hc' (by rw [hc'p]; exact hX0)
      rw [hl.eq_of_a hm' hX (hm'a.trans hc'p)] at hm'e
      have hpl : c'.pi < L + 1 := by
        have := (List.getElem?_eq_some_iff.mp hm'e).1; omega
      have hj : c'.pi - (i + 1) < L - i := by omega
      have hca' : c'.a = (c _ hj).a := by
        rw [hca]
        obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hm'e
        rw [← he]
        congr 1
        omega
      have hk := kidsAt_spec hkc _ hj
      refine ⟨fun t ht => ?_, by rw [hca']; exact hp0 (hregc _ hj) (by omega) hk.1, ?_⟩
      · rcases hbyte c' hc' t ht with h | ⟨he, -⟩ | ⟨he, -⟩ | ⟨j', hj', he, ht', he'⟩
        · exact .inr h
        · exact absurd (hca'.symm.trans (congrArg FNode.a he)) (hcX _ hj)
        · exact absurd (hca'.symm.trans (congrArg FNode.a he)) (hcR _ hj)
        · obtain rfl := hcinj _ hj j' hj' (hca'.symm.trans (congrArg FNode.a he))
          rw [hca'] at he' ⊢
          exact hkeep2 _ (hc _ hj) (hregc _ hj) hk.2.2 t ht' he'
      · have := word2_wrote hm (hregc _ hj) (by omega) (v := i + 2 + (c'.pi - (i + 1)))
          (by omega) hk.2.1
        rw [hca']
        rwa [show i + 2 + (c'.pi - (i + 1)) = c'.pi + 1 by omega] at this)
    (fun m hm' h1 h2 h3 => by
      intro b hb t ht
      rw [List.mem_singleton] at hb
      subst hb
      rcases hbyte m hm' t ht with h | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨j, hj, rfl, -⟩
      · exact h
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact absurd ⟨hcp j hj, by rw [hcpi]; omega⟩ h3)
  -- the function's blocks
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' := Coll.RtIn.write hr.2 hrt hs1 hk hm.df fun a h => (hRW a h).imp id
    fun ⟨y, hy, hin⟩ => ⟨y, hflat y hy, hin⟩
  have hagB : AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) st.data.dmem
      st'.data.dmem := by
    intro b hb' t ht
    exact agree_other hr.2 hrt hflat hs1 hRW (b := b) (List.mem_append_left _ hb')
      (fun hbW => (List.nodup_append.mp hnd).2.2 b hb' b (List.mem_append_left _ hbW) rfl)
      b (List.mem_singleton_self _) t ht
  exact ⟨hnodes,
    blkG_of hb hagB hrt', fun a h => (hcls a h).imp id fun ⟨y, hy, sz, hsz, h1, h2, _⟩ =>
      ⟨(y.a, y.size), node_mem_flat hy, (inRange_iff (hnw y hy)).mpr
        ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left hsz _)⟩⟩⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
