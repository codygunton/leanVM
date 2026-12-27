module

public import ProverAsm.Whir.X64.Ring.LoopFacts

/-!
# The coordinate weights' loops: the edges' common steps

- `WB.walk`: a walk whose writes are in the frame below the weights keeps `WB`;
- `cov_next`, `alias_ok`, `alignT_ok`, `r9_ok`: an edge's frame, aliases and bounds;
- `tab_loads`: `.LCPI648_0`'s and `.LCPI648_1`'s words at a loop cut;
- `ch_load`: a challenge's limb, loaded from the frame past the weights;
- `lw_add`, `lw_zero`: an element's limbs under `+` and at `0`.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Field.Lanes
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

public section

theorem lw0_add (x y : E) : lw0 (x + y) = lw0 x ^^^ lw0 y := k_add _ _
theorem lw1_add (x y : E) : lw1 (x + y) = lw1 x ^^^ lw1 y := k_add _ _
theorem lw2_add (x y : E) : lw2 (x + y) = lw2 x ^^^ lw2 y := k_add _ _

theorem gOf_var [Kraken.Labels] {σ : List (Nat × Sym)} (env : Env) {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) :
    gOf σ env j = env.vars j := by
  unfold gOf
  rw [sv_keep h]
  rfl

section
variable [Kraken.Labels] [Host]

/-- **An edge's aliases**: `B`'s are the tables' at their labels, and `al`'s. -/
theorem alias_ok {B : Cut2} {al : List (Sym × Nat × Int)} (hB : B.aliases = tabAl ++ al)
    (h6 : B.rs[6]? = some (110, 16)) (h7 : B.rs[7]? = some (111, 16)) {k : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (h110 : g 110 = (Kraken.Labels.label! tabA).toBitVec)
    (h111 : g 111 = (Kraken.Labels.label! tabB).toBitVec)
    (hal : ∀ q ∈ al, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hB] at hq
  rcases List.mem_append.mp hq with hq | hq
  · simp only [tabAl, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show (Kraken.Labels.label! tabA).toBitVec = _
      rw [Env.base_eq (show (B.envAt k g d).regions[6]? = some (g 110, 16) by
        show (B.regions g)[6]? = _; rw [Cut.regions_get, h6]; rfl), h110]
      simp
    · show (Kraken.Labels.label! tabB).toBitVec = _
      rw [Env.base_eq (show (B.envAt k g d).regions[7]? = some (g 111, 16) by
        show (B.regions g)[7]? = _; rw [Cut.regions_get, h7]; rfl), h111]
      simp
  · exact hal q hq

/-- **RSP an alias into the frame past the weights.** -/
theorem rspAl_ok {B : Cut2} (h0 : B.rs[0]? = some (17, 5256)) (h8 : B.rs[8]? = some (160, 8152)) {k : Nat}
    {m0 : MachineData} {g : Nat → BitVec 64} {d : MachineData} (h17 : g 17 = fragBase m0)
    (h160 : g 160 = fragBase m0 + BitVec.ofNat 64 9864) :
    ∀ q ∈ [rspAl], q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  show (B.envAt k g d).base 0 + BitVec.ofInt 64 8 = (B.envAt k g d).base 8 + BitVec.ofInt 64 (-9856)
  rw [Env.base_eq (show (B.envAt k g d).regions[0]? = some (g 17, 5256) by
      show (B.regions g)[0]? = _; rw [Cut.regions_get, h0]; rfl),
    Env.base_eq (show (B.envAt k g d).regions[8]? = some (g 160, 8152) by
      show (B.regions g)[8]? = _; rw [Cut.regions_get, h8]; rfl), h17, h160, BitVec.add_assoc]
  rfl

/-- **The tables' alignment.** -/
theorem alignT_ok {B : Cut2} (h6 : B.rs[6]? = some (110, 16)) (h7 : B.rs[7]? = some (111, 16)) {k : Nat}
    {g : Nat → BitVec 64} {d : MachineData} (ha110 : (g 110).toNat % 16 = 0) (ha111 : (g 111).toNat % 16 = 0) :
    ∀ q ∈ alignT, (q.1.eval (B.envAt k g d)).toNat < q.2 := by
  intro q hq
  simp only [alignT, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (BinOp.apply .and .W64 ((B.envAt k g d).base 6 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    rw [ProverAsm.Bus.X64.LayoutTables.and15_toNat, Env.base_eq (show (B.envAt k g d).regions[6]? = some (g 110, 16) by
      show (B.regions g)[6]? = _; rw [Cut.regions_get, h6]; rfl)]
    simp [ha110]
  · show (BinOp.apply .and .W64 ((B.envAt k g d).base 7 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    rw [ProverAsm.Bus.X64.LayoutTables.and15_toNat, Env.base_eq (show (B.envAt k g d).regions[7]? = some (g 111, 16) by
      show (B.regions g)[7]? = _; rw [Cut.regions_get, h7]; rfl)]
    simp [ha111]

omit [Host] in
/-- **R9's bound**: `24 j` for `j < 8`. -/
theorem r9_ok {env : Env} {j : Nat} (hj : j < 8) (h : env.vars 115 = BitVec.ofNat 64 (24 * j)) :
    ((Sym.var 115).eval env).toNat < 169 := by
  show (env.vars 115).toNat < 169
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

omit [Host] in
/-- **A challenge's limb**, loaded from the frame past the weights: `32 + 24 i + 8 j` into it is `9888 + 24 i + 8 j`
into the frame. -/
theorem ch_load {m0 : MachineData} {env : Env} {ch : List E} (hb : BytesAt env.mem0 (off (rspOf m0) 9888)
    (ch.flatMap E.toBytes))
    (h8 : env.base 8 = fragBase m0 + BitVec.ofNat 64 9864) {i j : Nat} (hi : i < ch.length) (hj : j < 3) :
    env.load 8 (32 + (24 * i + 8 * j)) 8 = (ch[i].limb ⟨j, hj⟩).lane.toBitVec :=
  load_of_bytes (o' := 24 * i + 8 * j) hb (by
    rw [h8, BitVec.add_assoc, ← BitVec.ofNat_add, fragBase_add m0 (by omega), off, BitVec.add_assoc,
      ← BitVec.ofNat_add, show 9864 + (32 + (24 * i + 8 * j)) - 8 = 9888 + (24 * i + 8 * j) by omega])
    (ch_limb hi hj)

end

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

/-- **`WB` across a change of memory** in the frame below the challenges' copy, the weights stored `w'`, the
ghosts it keeps but `w`'s the same. -/
theorem WB.frame (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {g g' : Nat → BitVec 64}
    {d d' : MachineData} {w : Nat} (hW : WB rt σ0 sc m0 sHat point sponge w g d) (hdf : d'.df = false)
    (hkd : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hWr : ∀ a, W a → InFrag m0 18008 a ∧ a.toNat < (rspOf m0).toNat + 9888) (hk1 : ∀ i < 40, g' i = g i)
    (hk2 : ∀ i ∈ [110, 111, 113, 114, 160], g' i = g i) {w' : Nat} (h112 : g' 112 = BitVec.ofNat 64 w')
    (hw' : w' < 192) (hWt : WeightsAt d'.dmem m0 (ch16 sponge) w') :
    WB rt σ0 sc m0 sHat point sponge w' g' d' := by
  obtain ⟨hPA, hFA, h110, h111, ha110, ha111, h160, -, -, h113, h114, -⟩ := hW
  have hk : Keeps g (Function.update g' 112 (g 112)) :=
    ⟨fun i hi => by rw [Function.update_of_ne (by omega)]; exact hk1 i hi, fun i hi => by
      by_cases e : i = 112
      · subst e; rw [Function.update_self]
      · rw [Function.update_of_ne e]
        exact hk2 i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega)⟩
  have hFA' : FrameApart m0 g' := fun q hq => by
    have := hk.frameApart hFA (by rw [Function.update_of_ne (by decide)]; exact hk1 26 (by decide)) q hq
    simp only [outerRs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa using this
  refine ⟨PA.keepW h hS hoff hPA hdf hkd hs hWr hk1, hFA', ?_, ?_, ?_, ?_, ?_, h112, hw', ?_, ?_, hWt⟩ <;>
    simp only [hk2 110 (by simp), hk2 111 (by simp), hk2 113 (by simp), hk2 114 (by simp), hk2 160 (by simp)] <;>
    assumption

/-- **A walk writing the frame below the weights keeps `WB`.** -/
theorem WB.walk (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 8 Out H A P g st (rtRel σ0.own))
    (hrs : A.rs[0]? = some (17, 5256)) {w : Nat} (hW : WB rt σ0 sc m0 sHat point sponge w g st.data)
    {S' : SState} (hm : Match (A.envAt k g st.data) S' st'.data) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 5256)) = true) (hw : writesWithin S' lim = true)
    {g' : Nat → BitVec 64} (hk : Keeps g g') : WB rt σ0 sc m0 sHat point sponge w g' st'.data := by
  have hR8 : 8 ≤ (rspOf m0).toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hs : SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) :=
    hm.sameOutside_within hA.wf hw
  have hby := fun a (ha : InLim (A.envAt k g st.data) lim a) => lim0_byte hA hrs hR8 hRnw hl ha
  exact hW.frame h hS hoff (hm.df.trans hW.1.1.1.1.1.1) (hm.kept_ro hA.wf) hs
    (fun a ha => ⟨(hby a ha).1, by have := (hby a ha).2; omega⟩) hk.1
    (fun i hi => hk.2 i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega))
    ((hk.2 112 (by simp)).trans hW.2.2.2.2.2.2.2.1) hW.2.2.2.2.2.2.2.2.1
    (weightsAt_keep hW.2.2.2.2.2.2.2.2.2.2.2 hW.2.2.2.2.2.2.2.2.1.le hRnw hs fun a ha => .inl (hby a ha).2)

/-- **An edge's frame**, its dirty ranges and writes covered, the weights the heap part on both sides. -/
theorem cov_next {A B : Cut2} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true) {g : Nat → BitVec 64} {d d' : MachineData} :
    ∀ a, InLim (A.envAt k g d) (A.dirty ++ lim) a ∨ HW m0 g a →
      InLim (B.envAt k (gOf σ (A.envAt k g d)) d') B.dirty a ∨ HW m0 (gOf σ (A.envAt k g d)) a :=
  fun _ h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr

/-- **The tables' words at a loop cut**: `.LCPI648_0`'s and `.LCPI648_1`'s. -/
theorem tab_loads (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) A P g st (rtRel σ0.own)) (hd : A.dirty = dirtyL)
    (hro : A.ro = [1, 2, 3, 6, 7]) (hrs : ∀ r < 9, A.rs[r]? = rsL[r]?) (hFA : FrameApart m0 g)
    (h110 : g 110 = (Kraken.Labels.label! tabA).toBitVec) (h111 : g 111 = (Kraken.Labels.label! tabB).toBitVec) :
    (A.envAt k g st.data).load 6 0 8 = BitVec.ofNat 64 tab0 ∧ (A.envAt k g st.data).load 6 8 8 = BitVec.ofNat 64 tab1 ∧
      (A.envAt k g st.data).load 7 0 8 = 3#64 ∧ (A.envAt k g st.data).load 7 8 8 = 4#64 := by
  have hr6 : (A.envAt k g st.data).regions[6]? = some ((Kraken.Labels.label! tabA).toBitVec, 16) := by
    show (A.regions g)[6]? = _
    rw [Cut.regions_get, hrs 6 (by decide), ← h110]
    rfl
  have hr7 : (A.envAt k g st.data).regions[7]? = some ((Kraken.Labels.label! tabB).toBitVec, 16) := by
    show (A.regions g)[7]? = _
    rw [Cut.regions_get, hrs 7 (by decide), ← h111]
    rfl
  have hA6 := tab_bytes h hA hd hro hrs (.inl rfl) (t := (tabA, shuffleA)) (by simp [openTables, tabA]) rfl hr6
    (by rw [← h110]; exact hFA (110, 16) (by simp [outerRs]))
  have hA7 := tab_bytes h hA hd hro hrs (.inr rfl) (t := (tabB, [3, 4].flatMap wordBytes))
    (by simp [openTables, tabB]) rfl hr7 (by rw [← h111]; exact hFA (111, 16) (by simp [outerRs]))
  have hb6 : (A.envAt k g st.data).base 6 = (Kraken.Labels.label! tabA).toBitVec := Env.base_eq hr6
  have hb7 : (A.envAt k g st.data).base 7 = (Kraken.Labels.label! tabB).toBitVec := Env.base_eq hr7
  refine ⟨load_of_bytes (w := UInt64.ofNat tab0) (o' := 0) hA6 (by rw [hb6]) (by decide),
    load_of_bytes (w := UInt64.ofNat tab1) (o' := 8) hA6 (by rw [hb6]) (by decide),
    load_of_bytes (w := 3) (o' := 0) hA7 (by rw [hb7]) (by decide),
    load_of_bytes (w := 4) (o' := 8) hA7 (by rw [hb7]) (by decide)⟩

end

end ProverAsm.Whir.X64.Ring
