module

public import ProverAsm.Whir.X64.PcsOpen.Steps
public import ProverAsm.Bus.X64.Balance.LayoutsPre

/-!
# `pcs::open`: words in blocks, and a step over `grow_one`

- `Us d b ws`: the `usize`s `ws` from `b`. `us_at` reads them from a leaf's state, `us_move` copies them, `us_bytes`
  gives the byte string that the heap tracks.
- `fresh_block`: a whole block as a cut's last region. `reword`: a cut with other words for the same bytes.
- `grow_step`: from the leaf at a call of `grow_one` to the cut after it, with the new block as region 7. The cut at the
  call (`D`) is one of the leaf's own state: no instruction runs between the two.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 (usizeAt_of_bytes bytes_of_usizeAt wordAt_of_usizeAt)
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Contract.Whir

set_option Elab.async false

@[expose] public section

/-! ## Words -/

/-- The word `v` is at `off` in region `r` of the state. -/
def found (r off : Nat) (v : Sym) (Sy : SState) : Bool :=
  (List.range 8).all fun t => findWrite r (off + t) (Sy.mem ++ Sy.known) == some (v, t)

/-- The words `vs` are region `r`'s first. -/
def foundAll (r : Nat) (vs : List Sym) (Sy : SState) : Bool :=
  (List.range vs.length).all fun i => found r (8 * i) (vs.getD i (.lit 0)) Sy

/-- The `usize`s `ws` from `b`. -/
def Us (d : DataMem) (b : BitVec 64) (ws : List Nat) : Prop :=
  ∀ i (h : i < ws.length), UsizeAt d (off b (8 * i)) ws[i]

theorem found_usize [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {r : Nat}
    {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n)) {o : Nat} {v : Sym} (ho : o + 8 ≤ n)
    (hf : found r o v Sy = true) : UsizeAt d.dmem (b + BitVec.ofNat 64 o) (v.eval env).toNat :=
  usizeAt_of_bytes fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.withKnownMemory.mem r b n hb (o + t) (by omega)]
    unfold memByte
    rw [beq_iff_eq.mp (List.all_eq_true.mp hf t (List.mem_range.mpr ht))]

theorem us_at [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {r : Nat} {b : BitVec
    64}
    {n : Nat} (hb : env.regions[r]? = some (b, n)) {vs : List Sym} (hn : 8 * vs.length ≤ n)
    (hf : foundAll r vs Sy = true) {ws : List Nat} (hv : vs.map (·.eval env) = ws.map (BitVec.ofNat 64))
    (hw : ∀ w ∈ ws, w < 2 ^ 64) : Us d.dmem b ws := by
  intro i hi
  have hl : vs.length = ws.length := by simpa using congrArg List.length hv
  have hi' : i < vs.length := by omega
  have h := found_usize hm hb (o := 8 * i) (by omega) (List.all_eq_true.mp hf i (List.mem_range.mpr hi'))
  have e : (vs.getD i (.lit 0)).eval env = BitVec.ofNat 64 ws[i] := by
    have h1 := congrArg (fun l => l[i]?) hv
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some,
      Option.some.injEq] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact h1
  rwa [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hw _ (List.getElem_mem hi))] at h

theorem us_move {d d' : DataMem} {b b' : BitVec 64} {ws : List Nat} (h : Us d b ws)
    (hc : ∀ j < 8 * ws.length, d'.get? (b' + BitVec.ofNat 64 j) = d.get? (b + BitVec.ofNat 64 j)) : Us d' b' ws := by
  intro i hi
  have h1 := h i hi
  have h2 := usizeAt_of_bytes (d := d') (a := off b' (8 * i)) (x := BitVec.ofNat 64 ws[i]) fun t ht => by
    have := bytes_of_usizeAt h1 t ht
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
    rw [hc _ (by omega)]
    exact this
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1.1] at h2

theorem us_bytes {d : DataMem} : ∀ {ws : List Nat} {b : BitVec 64}, Us d b ws → BytesAt d b (wordsLE ws)
  | [], _, _ => fun _ hi => absurd hi (Nat.not_lt_zero _)
  | w :: ws, b, h => by
    have h0 : UsizeAt d b w := by
      have := h 0 (Nat.succ_pos _)
      rwa [show off b (8 * 0) = b from BitVec.add_zero _] at this
    have ht : BytesAt d (off b 8) (wordsLE ws) := us_bytes fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [show off (off b 8) (8 * i) = off b (8 * (i + 1)) by
        unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega]
    have key : BytesAt d b (LeanVM.Protocol.KeccakHash.wordBytes w.toUInt64 ++ wordsLE ws) := by
      intro i hi
      rw [List.length_append, NativeRustc.length_wordBytes] at hi
      by_cases hc : i < 8
      · rw [List.getElem_append_left (by rw [NativeRustc.length_wordBytes]; exact hc)]
        exact h0.2 i _
      · rw [List.getElem_append_right (by rw [NativeRustc.length_wordBytes]; omega)]
        have := ht (i - 8) (by omega)
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
        simp only [NativeRustc.length_wordBytes]
        exact this
    exact key

/-- The value `v`, the ghost `j` a literal. -/
def litV (j n : Nat) : Sym → Sym
  | .var i => if i = j then .lit n else .var i
  | v => v

theorem litV_eval [Kraken.Labels] {env : Env} {j n : Nat} (h : env.vars j = BitVec.ofNat 64 n) (v : Sym) :
    (litV j n v).eval env = v.eval env := by
  cases v with
  | var i =>
    show (if i = j then Sym.lit n else .var i).eval env = _
    by_cases hi : i = j
    · rw [ite_eq_left hi, hi]
      exact h.symm
    · rw [ite_eq_right hi]
  | _ => rfl

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k : Nat} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st1 : MachineState}
  {old new new' : List (BitVec 64 × Nat)} {txt txt' : List (BitVec 64 × List UInt8)}

/-- Other facts at a cut. -/
theorem facts (hA : AtC a m0 k A P g st) (h : P' g st.data) : AtC a m0 k A P' g st := { hA with p := h }

/-- **A cut with other words**: those of `A`, the ghost `j` as its value, and the words `vs` of region `r`. -/
theorem reword (hA : AtC a m0 k A P g st) {j n : Nat} (hj : g j = BitVec.ofNat 64 n) {r : Nat} {b : BitVec 64} {m : Nat}
    (hr : (A.regions g)[r]? = some (b, m)) {vs : List Sym} {ws : List Nat}
    (hv : vs.map (·.eval (A.envAt k g st.data)) = ws.map (BitVec.ofNat 64)) (hu : Us st.data.dmem b ws)
    (hB : B = { A with words := B.words })
    (hck : ∀ w ∈ B.words, w ∈ (A.words.map fun w => { w with v := litV j n w.v }) ++ usW r vs) (h : P' g st.data) :
    AtC a m0 k B P' g st := by
  rw [hB]
  refine ⟨hA.pc, hA.fixed, hA.wf, ?_, hA.kept, hA.frame, hA.outer, hA.born, h⟩
  refine { hA.m with known := fun w hw i hi => ?_ }
  rcases List.mem_append.mp (hck w hw) with hw | hw
  · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
    refine (hA.m.known w0 hw0 i hi).trans ?_
    rw [← litV_eval (env := A.envAt k g st.data) hj w0.v]
    rfl
  · obtain ⟨t, ht, rfl⟩ := List.mem_mapIdx.mp hw
    have hl : vs.length = ws.length := by simpa using congrArg List.length hv
    have ht' : t < ws.length := by omega
    have hb := bytes_of_usizeAt (hu t ht') i hi
    have e : vs[t].eval (A.envAt k g st.data) = BitVec.ofNat 64 ws[t] := by
      have h1 := congrArg (fun l => l[t]?) hv
      simpa only [List.getElem?_map, List.getElem?_eq_getElem ht, List.getElem?_eq_getElem ht', Option.map_some,
        Option.some.injEq] using h1
    show st.data.dmem.get? ((A.envAt k g st.data).base r + BitVec.ofNat 64 (8 * t + i)) =
      some (byteOf (vs[t].eval (A.envAt k g st.data)) i)
    rw [Env.base_eq (env := A.envAt k g st.data) hr, e, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hb

omit [Host] in
/-- The same blocks in another order. -/
theorem HeapAt.swap [Kraken.Labels] {x y : BitVec 64 × Nat} {d : MachineData} (h : HeapAt rt S σ0 m0 old [x, y] txt d) :
    HeapAt rt S σ0 m0 old [y, x] txt d := by
  obtain ⟨⟨σ, h⟩, hdf, hpw⟩ := h
  have hp : ∀ z, z ∈ [y, x] ↔ z ∈ [x, y] := fun z => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact or_comm
  refine ⟨⟨σ, h.rtAt, h.thr, h.kept, h.same, h.own, fun z => (h.live z).trans (or_congr Iff.rfl (hp z).symm),
    fun z hz => h.base z ((hp z).mp hz), fun z hz => h.fresh z ((hp z).mp hz),
    fun t ht => ⟨(h.txt t ht).1.imp fun z hz => ⟨(hp z).mpr hz.1, hz.2⟩, (h.txt t ht).2⟩⟩, hdf, ?_⟩
  have h1 := (List.pairwise_cons.mp hpw).1 y (List.mem_singleton_self _)
  exact List.pairwise_cons.mpr ⟨fun z hz => by
    rw [List.mem_singleton.mp hz]
    unfold Apart at *
    omega, List.pairwise_singleton _ _⟩

/-- **A whole block as the last region of a cut.** -/
theorem fresh_block (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem)
    (hA : AtC a m0 k A P g st) (hcA : cutOk A = true) (hcB : cutOk B = true) (hg : ∀ j < 21, g' j = g j) {p : Nat}
    (hB : B.rs.length = p + 1) (hbp : p ∈ B.born) {x : BitVec 64 × Nat} (hr : (B.regions g')[p]? = some x)
    {d : MachineData} (hH : HeapAt rt S σ0 m0 old new txt d) (hx : x ∈ new)
    (hoth : ∀ r, 6 ≤ r → r < p → ∀ y, (B.regions g')[r]? = some y → Apart x.1 x.2 y.1 y.2) :
    Fresh2 m0 d (Out a m0) B g' p := by
  obtain ⟨⟨τ, h⟩, -, -⟩ := hH
  obtain ⟨hmap, hnw, -, -, h0, -⟩ := h.rtAt.2.1.2.2 _ (h.mem_live hx)
  refine fresh_last (n := x.2) (b := x.1) hB hbp hr h0 hmap hnw
    (fun i hi => base_out hE hS ho (h.base _ hx _ (inRange_lt hi))) fun r hrp b2 n2 hb2 => ?_
  rcases Nat.lt_or_ge r 6 with hr6 | hr6
  · obtain ⟨h1, -, h3⟩ := low_mine hA hcA hcB hg hr6 hb2
    exact .inl ⟨h1, h3⟩
  · exact .inr (hoth r hr6 hrp _ hb2)

/-! ## A step over `grow_one` -/

/-- What `grow_step` asks of its cuts, but for the edges. `(ky, ny)` is the block that stays, `jv` the ghost of the full
one of `c` words, `jp` and `jc` those of the new block and its capacity; the `Vec`'s header is at `o` in the frame. -/
abbrev GrowCk (D Bc Bn : Cut2) (i o c ky ny jc jp jv : Nat) : Prop :=
  D.rs = baseRs ++ [(ky, ny)] ∧ Bc.rs = baseRs ++ [(ky, ny)] ∧ Bn.rs = baseRs ++ [(ky, ny), (jp, 8 * max (2 * c) 4)] ∧
    D.born = [6] ∧ Bc.born = [6] ∧ Bn.born = [6, 7] ∧ D.aliases = [] ∧ Bc.aliases = [] ∧ Bn.aliases = [] ∧
    Bc.i = i ∧ Bn.i = i ∧ found 0 o (.lit c) D.S = true ∧ found 0 (o + 8) (.var jv) D.S = true ∧
    D.S.reg .rdi = some (.ptr 0 (o : Int)) ∧ jc ≠ jp ∧ ky ≠ jc ∧ ky ≠ jp ∧ 8 ≤ o ∧ o + 16 ≤ 336 ∧ 0 < c ∧ c < 2 ^ 32 ∧
    cutOk Bc = true ∧ cutOk Bn = true

/-- The facts after `grow_one`: the ghosts but the two new ones are `gD`'s, and the new block has the words `ws`. -/
def Grown (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (gD : Nat → BitVec 64) (c ky ny jc jp : Nat)
    (ws : List Nat) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∀ j, j ≠ jc → j ≠ jp → g' j = gD j) ∧ g' jc = BitVec.ofNat 64 (max (2 * c) 4) ∧ (g' jp).toNat % 8 = 0 ∧
    HeapAt rt S σ0 m0 [] [(g' jp, 8 * max (2 * c) 4), (g' ky, ny)] [] d ∧ Us d.dmem (g' jp) ws

/-- **From the leaf at `grow_one`'s call to the cut after it.** -/
theorem grow_step {Stp : MachineState → Prop} {Sg : Nat} {l : Label} (hgrow : GrowOnce ProverX64V3Clmul.Runtime.AllocAbort rt Sg l) (hStp : Names m0 k Stp) (hl : l = growLabel)
    (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) (hA : AtC a m0 k A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    {σ : List (Nat × Sym)} {D Bc Bn : Cut2} {lim : List (Nat × Nat × Nat)} {o c ky ny jc jp jv : Nat}
    (hck : GrowCk D Bc Bn i o c ky ny jc jp jv) (h1 : edgeOk2 σ A D 7 Sy lim = true)
    (h1' : (cutOk A && cutOk D && limOk A lim && σ.all fun q => decide (21 ≤ q.1)) = true)
    (h2 : callOk2 [] [] [(0, o, jc), (0, o + 8, jp)] D Bc 7 D.S [] [(0, o, o + 16)] [] = true)
    (h2' : callCk D Bc [] [] [(0, o, jc), (0, o + 8, jp)] D.S [] [(0, o, o + 16)] = true)
    (h3 : edgeOk2 [] Bc Bn 7 Bc.S [] = true)
    (hH : HeapAt rt S σ0 m0 [] [(gOf σ (A.envAt k g st.data) jv, 8 * c), (gOf σ (A.envAt k g st.data) ky, ny)] []
        st1.data)
    {ws : List Nat} (hus : Us st1.data.dmem (gOf σ (A.envAt k g st.data) jv) ws) (hwl : ws.length ≤ c) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', AtC a m0 k Bn
      (Grown rt S σ0 m0 (gOf σ (A.envAt k g st.data)) c ky ny jc jp ws) g' st2) ∨ Stp st2) st1 := by
  obtain ⟨hDr, hCr, hNr, hDb, hCb, hNb, hDa, hCa, hNa, hCi, hNi, hf1, hf2, hDi, hjcp, hk1, hk2, ho1, ho2, hc, hc32, hcC,
    hcN⟩ := hck
  have hS : 336 ≤ S := by omega
  generalize hgD : gOf σ (A.envAt k g st.data) = gD at hH hus
  have hD : AtC a m0 k D (fun _ _ => True) gD ⟨st1.data, Host.addrOf (k + D.i)⟩ := by
    rw [← hgD]
    exact next hE hS hA (st1 := ⟨st1.data, Host.addrOf (k + D.i)⟩) hm rfl h1 h1'
      (fresh2_none (by rw [hDr]; exact Nat.le_refl 7)) (fun q hq => by rw [hDa] at hq; cases hq) trivial
  have hmD : Match (D.envAt k gD st1.data) D.S st1.data := hD.m
  have hb0 : (D.envAt k gD st1.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 336, 344) := by
    show (D.regions gD)[0]? = _
    rw [Cut.regions_get, hDr]
    show some (gD 17, 344) = _
    rw [base17 hD.fixed]
  have hrdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 336 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hmD.regs .rdi _ hDi]
    show (D.envAt k gD st1.data).base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [Env.base_eq hb0, BitVec.ofInt_natCast]
  have hbN : (rspOf m0 - BitVec.ofNat 64 336).toNat = (rspOf m0).toNat - 336 := rsp_sub hE hS
  have hst := stk hE
  have hrN : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 336 + o := by
    rw [hrdi, toNat_add_ofNat _ _ (by omega), hbN]
  have hraw : Statement.RawVec.RawVecAt st1.data.dmem (reg st1.data .rdi) ⟨BitVec.ofNat 64 c, gD jv⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hrdi]
      exact wordAt_of_usizeAt (found_usize hmD hb0 (by omega) hf1)
    · rw [hrdi, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      exact wordAt_of_usizeAt (found_usize hmD hb0 (by omega) hf2)
  have hap : Apart (gD jv) (8 * c) (gD ky) ny := (List.pairwise_cons.mp hH.2.2).1 (gD ky, ny) (List.mem_singleton_self
      _)
  have hne : ((gD ky, ny) : BitVec 64 × Nat) ≠ (gD jv, 8 * c) := fun he => by
    obtain ⟨h3, h4⟩ := Prod.mk.inj he
    rw [h3, h4] at hap
    unfold Apart at hap
    omega
  have hreg6 : ∀ {B : Cut2} {rs : List (Nat × Nat)} (g : Nat → BitVec 64), B.rs = baseRs ++ (ky, ny) :: rs →
      (B.regions g)[6]? = some (g ky, ny) := fun g h => by
    rw [Cut.regions_get, h]
    rfl
  refine (grow_call (P' := Grown rt S σ0 m0 gD c ky ny jc jp ws) (new' := [(gD ky, ny)]) hgrow hStp hl hSg hE
    (fun _ h => no_old h) hD (st1 := st1) hmD hpc hCi h2 h2' hH ho1 ho2 hrdi (fun q hq => ?_) hc (by omega) hraw
    List.mem_cons_self (fun x => ?_) (List.sublist_cons_self _ _) (fun r hr b n hb => ?_) (fun t ht => by cases ht)
    fun d2 w hw1 hw2 hal hcp hH2 => ⟨(fun c hc => by cases hc), fresh2_none (by rw [hCr]; exact Nat.le_refl 7),
      (fun q hq => by rw [hCa] at hq; cases hq), ?_⟩).mono fun st2 h => h.imp (fun hC => ?_) id
  · rw [inRange_iff (by omega), hrN] at hq
    exact ⟨(0, o, o + 16), List.mem_singleton_self _, _, _, hb0, by simp only; omega, by simp only; omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => ⟨.inr h, h ▸ hne⟩, fun h => h.1.resolve_left h.2⟩
  · rw [hDb, List.mem_singleton] at hr
    subst hr
    rw [hreg6 (rs := []) gD hDr, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, List.mem_singleton_self _, fun i hi => inRange_lt hi⟩
  · have e0 : (D.envAt k gD st1.data).base 0 = rspOf m0 - BitVec.ofNat 64 336 := Env.base_eq hb0
    have ec : gC [] [] [(0, o, jc), (0, o + 8, jp)] (D.envAt k gD st1.data) d2 jc = BitVec.ofNat 64 (max (2 * c)
        4) := by
      rw [← hw1, hrdi, ← e0]
      unfold gC
      simp only [List.find?_nil, List.find?_cons, beq_self_eq_true]
    have ep : gC [] [] [(0, o, jc), (0, o + 8, jp)] (D.envAt k gD st1.data) d2 jp = w := by
      rw [← hw2, hrdi, ← e0, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      unfold gC
      simp only [List.find?_nil, List.find?_cons, beq_self_eq_true, beq_eq_false_iff_ne.mpr hjcp]
    have eo : ∀ j, j ≠ jc → j ≠ jp →
        gC [] [] [(0, o, jc), (0, o + 8, jp)] (D.envAt k gD st1.data) d2 j = gD j := fun j hj1 hj2 =>
      gC_gok [] [] [(0, o, jc), (0, o + 8, jp)] (D.envAt k gD st1.data) d2 j (by
        simp only [exOf, List.map_nil, List.map_cons, List.nil_append, List.contains_eq_mem, List.mem_cons,
          List.not_mem_nil, or_false, decide_eq_false_iff_not, not_or]
        exact ⟨hj1, hj2⟩)
    refine ⟨eo, ec, ?_, ?_, ?_⟩
    · show (gC _ _ _ (D.envAt k gD st1.data) d2 jp).toNat % 8 = 0
      rw [ep]
      exact hal
    · show HeapAt rt S σ0 m0 [] [(gC _ _ _ (D.envAt k gD st1.data) d2 jp, _), (gC _ _ _ (D.envAt k gD st1.data) d2 ky,
        ny)]
        [] d2
      rw [ep, eo ky hk1 hk2]
      exact hH2
    · show Us d2.dmem (gC _ _ _ (D.envAt k gD st1.data) d2 jp) ws
      rw [ep]
      exact us_move hus fun j hj => hcp j (by omega)
  · generalize gC [] [] [(0, o, jc), (0, o + 8, jp)] (D.envAt k gD st1.data) st2.data = gC' at hC
    have hp := hC.p
    refine ⟨gC', next (P' := Grown rt S σ0 m0 gD c ky ny jc jp ws) (σ := []) (B := Bn) hE hS hC (st1 := st2) hC.m
      (by rw [hNi, ← hCi]; exact hC.pc) h3 (by rw [hcC, hcN]; rfl)
      (fresh_block (x := (gC' jp, 8 * max (2 * c) 4)) hE hS (fun _ h => no_old h) hC hcC hcN (fun _ _ => rfl)
        (by rw [hNr]; rfl) (by rw [hNb]; decide) ?_ hp.2.2.2.1 List.mem_cons_self fun r hr1 hr2 y hy => ?_)
      (fun q hq => by rw [hNa] at hq; cases hq) hp⟩
    · rw [Cut.regions_get, hNr]
      rfl
    · obtain rfl : r = 6 := by omega
      rw [hreg6 _ hNr, Option.some.injEq] at hy
      rw [← hy]
      exact (List.pairwise_cons.mp hp.2.2.2.1.2.2).1 _ (List.mem_singleton_self _)

end

end

end ProverAsm.Whir.X64.PcsOpen
