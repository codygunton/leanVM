module

public import ProverAsm.Bus.X64.Sort.QsU.Lp
public import ProverAsm.Bus.X64.Sort.QsL.Start

/-!
# `quicksort<usize>`: the pivot's swap and the partition's start

`swap_mem`: a leaf that swaps two elements of the slice (`swW`), its other bytes kept. `an_step`: the ancestor test,
the pivot `cur[i]` swapped to `v[0]`, to the equal partition's start (the pivot at most the ancestor pivot, so at
most every element) or the other's; `pz_step`: no ancestor pivot, to the other's. `ps_step`: from a partition's
start, the first turn (`cyc_init`); the leaves for fewer than `4` elements are ruled out.
-/

namespace ProverAsm.Bus.X64.Sort.QsU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverX64V3Clmul.Std.UsizeLt4
open QsL (σOf limOf keeps)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A swap in memory**: a leaf whose writes swap the words of region `ra` (`cur[0]`) and region `rb` (`cur[i]`),
writing nothing else of the slice: the slice `pre ++ cur` becomes `pre ++ swapL cur 0 i`. -/
theorem swap_mem (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ 8 F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) {pre cur : List Nat}
    (hv : ElemsAt UsizeAt 8 st.data.dmem (reg m0 .rdi) (pre ++ cur)) (hlen : pre.length + cur.length = xs.length)
    {ra rb i : Nat} (hi : i < cur.length)
    (rA : (A.envAt k g st.data).regions[ra]? = some (off (reg m0 .rdi) (8 * pre.length), 8))
    (rB : (A.envAt k g st.data).regions[rb]? = some (off (reg m0 .rdi) (8 * (pre.length + i)), 8))
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true)
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ F) ∨ ((q.1 = ra ∨ q.1 = rb) ∧ q.2.2 ≤ 8))
    (hW : swW ra rb Sy.mem = true) :
    ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) (pre ++ swapL cur 0 i) := by
  have hend := slice_end hpre.1.1
  set v := reg m0 .rdi with hvdef
  have ad : ∀ a, a ≤ 8 * xs.length → (v + BitVec.ofNat 64 a).toNat = v.toNat + a :=
    fun a ha => toNat_add_ofNat _ _ (by omega)
  have hf : ∀ t < 8, findWrite ra t Sy.mem = some (.load rb (8 * (t / 8)) 8, t % 8) ∧
      findWrite rb t Sy.mem = some (.load ra (8 * (t / 8)) 8, t % 8) := fun t ht => by
    have := List.all_eq_true.mp hW t (List.mem_range.2 ht)
    simpa only [Bool.and_eq_true, beq_iff_eq] using this
  have hso := hm.sameOutside_within hA.wf hw
  have hkeep : ∀ a, a < 8 * xs.length → ¬(8 * pre.length ≤ a ∧ a < 8 * pre.length + 8) →
      ¬(8 * (pre.length + i) ≤ a ∧ a < 8 * (pre.length + i) + 8) →
      st'.data.dmem.get? (v + BitVec.ofNat 64 a) = st.data.dmem.get? (v + BitVec.ofNat 64 a) := by
    intro a ha h1 h2
    refine hso _ fun ⟨q, hq, b, n, hb, hq1, hq2⟩ => ?_
    have aa := ad a ha.le
    rcases hl q hq with ⟨h0, hF⟩ | ⟨hr, hn⟩
    · have hfr : Qs.Fr F m0 (v + BitVec.ofNat 64 a) := fr_of hpre hS hA hA0 h0 hF hb hq1 hq2
      have hsl : Sl 8 xs m0 (v + BitVec.ofNat 64 a) := by
        unfold Sl; rw [← hvdef, inRange_iff (by omega), aa]; omega
      exact (sl_byte hpre hsl).2.2 (scratch_scratchRet' (fr_scratch hpre hS hfr))
    · rcases hr with hr | hr <;> rw [hr] at hb
      · rw [rA] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        rw [aa, off, ad _ (by omega)] at hq1 hq2
        exact h1 ⟨by omega, by omega⟩
      · rw [rB] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        rw [aa, off, ad _ (by omega)] at hq1 hq2
        exact h2 ⟨by omega, by omega⟩
  have hsplit := (ElemsAt.append (A := pre) (B := cur)).mp hv
  have hw' : ∀ j t, off v (8 * pre.length) + BitVec.ofNat 64 (8 * j + t) =
      v + BitVec.ofNat 64 (8 * (pre.length + j) + t) := fun j t => by
    rw [off, addr_add]; congr 2; ring
  have m1 := hA.wf.mapped _ _ _ rA
  have m2 := hA.wf.mapped _ _ _ rB
  have cA := copy_bytes hm.mem rA rB (o := 0) (o' := 0) (sz := 8) (by omega) (by omega) m2 (fun t ht => by
    rw [Nat.zero_add, Nat.zero_add]; exact (hf t ht).1)
  have cB := copy_bytes hm.mem rB rA (o := 0) (o' := 0) (sz := 8) (by omega) (by omega) m1 (fun t ht => by
    rw [Nat.zero_add, Nat.zero_add]; exact (hf t ht).2)
  have hM : ElemsAt UsizeAt 8 st'.data.dmem (off v (8 * pre.length)) (cyc cur i 0 (cur.getD 0 default)) := by
    refine ElemsAt.cyc usizeAt_moves hi (by omega) hsplit.2 (fun _ t ht => ?_) ?_ (fun r hr hr0 hri t ht => ?_)
    · have := cA t ht
      simp only [Nat.zero_add] at this
      rw [Nat.mul_zero, Nat.zero_add, this]
      show st.data.dmem.get? _ = _
      rw [off, off, addr_add, addr_add]
      congr 3
      ring
    · have hx0 := hsplit.2 0 (by omega)
      rw [getD_eq (by omega : 0 < cur.length)]
      refine usizeAt_moves _ _ _ _ _ hx0 fun t ht => ?_
      have e1 : off (off v (8 * pre.length)) (8 * i) = off v (8 * (pre.length + i)) := by
        rw [off, off, off, addr_add, Nat.mul_add]
      have e2 : off (off v (8 * pre.length)) (8 * 0) = off v (8 * pre.length) := by
        show _ + BitVec.ofNat 64 0 = _; exact BitVec.add_zero _
      have := cB t ht
      simp only [Nat.zero_add] at this
      rw [e1, e2]
      exact this
    · rw [hw' r t]
      exact hkeep _ (by omega) (fun h => by omega) (fun h => by omega)
  refine (ElemsAt.append (A := pre) (B := swapL cur 0 i)).mpr ⟨?_, hM⟩
  exact ElemsAt.of_eq usizeAt_local hsplit.1 fun a ha => hkeep a (by omega) (fun h => by omega) (fun h => by omega)

omit [Host] in
/-- A partition's start's regions: the GOT slot, `v[0..2)`. -/
theorem ps_regions [Kraken.Labels] (eq : Bool) {g' : Nat → BitVec 64} {pl : Nat} (e18 : g' 18 = gotAddr "memcpy")
    (e20 : g' 20 = off (reg m0 .rdi) (8 * pl)) :
    (psc eq).regions g' = (g' 17, F + 8) :: ([RK.got, .el pl 2]).map fun κ => (κ.addr m0, κ.size) := by
  cases eq
  · show [(g' 17, F + 8), (g' 18, 8), (g' 20, 16)] = _; rw [e18, e20]; rfl
  · show [(g' 17, F + 8), (g' 18, 8), (g' 20, 16)] = _; rw [e18, e20]; rfl

/-- **A leaf of the pivot's swap into a partition's start** `psc eq`: the pivot `cur[i]` at the front, the slice
after it `ys`; the equal partition's pivot at most every element (`hlow`). -/
theorem to_ps (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ 8 F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hA1 : A.rs[1]? = some (18, 8)) (hAl : A.labels = labels0)
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {eq : Bool}
    (hpc : st'.pc = Host.addrOf (k + (psc eq).i)) (hok : edgeOk2 (σOf (psc eq) Sy) A (psc eq) 2 Sy (limOf A) = true)
    (hkp : keeps (σOf (psc eq) Sy) [20, 21, 22, 23] = true) {rp : Nat} (hW : swW 2 rp Sy.mem = true)
    (hl : ∀ q ∈ limOf A, (q.1 = 0 ∧ q.2.2 ≤ F) ∨ ((q.1 = 2 ∨ q.1 = rp) ∧ q.2.2 ≤ 8))
    (hdf : st.data.df = false) {σc : RtState} {pre cur : List Nat} (hrt : RtNow 8 rt S σ xs m0 σc st.data)
    (hloop : Loop UsizeAt 8 Le xs m0 g st.data pre cur) (h33 : 33 ≤ cur.length) (hlim : Lim1 L g) {i : Nat}
    (hi : i < cur.length)
    (rA : (A.envAt k g st.data).regions[2]? = some (off (reg m0 .rdi) (8 * pre.length), 8))
    (rB : (A.envAt k g st.data).regions[rp]? = some (off (reg m0 .rdi) (8 * (pre.length + i)), 8))
    (hlow : eq = true → ∀ y ∈ cur, cur.getD i default ≤ y) :
    AtQ 8 F k S σ xs m0 (psc eq) (PPs rt S L σ xs m0 eq) (gOf (σOf (psc eq) Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf (psc eq) Sy) (A.envAt k g st.data) with hg'
  obtain ⟨hv, hperm, hdone, e20, e21, hanc⟩ := hloop
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have gk : ∀ j ∈ [20, 21, 22, 23], g' j = g j := fun j hj => keeps_g hkp hj
  have h17 : g' 17 = g 17 := by show (sv _ 17).eval _ = _; rw [QsL.sv_low2 hok (by decide)]; rfl
  have h18 : g' 18 = gotAddr "memcpy" :=
    got_keep hA hA1 hAl hok (by cases eq <;> rfl) (by cases eq <;> rfl)
  have hw := ww_of_edgeOk2 hok
  have hlo : LimOk 8 F xs m0 A g (limOf A) := fun q hq => by
    rcases hl q hq with h | ⟨hr | hr, hn⟩
    · exact .inl h
    · refine .inr ⟨_, 8, by rw [hr]; exact rA, hn, 8 * pre.length, by omega, rfl⟩
    · refine .inr ⟨_, 8, by rw [hr]; exact rB, hn, 8 * (pre.length + i), by omega, rfl⟩
  obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw hlo
  have hmem := swap_mem hpre hS hA hA0 hv hlen hi rA rB hm hw hl hW
  have hsw := QsL.swapL_cons hi
  set ys := (swapL cur 0 i).tail with hys
  have hsp : (swapL cur 0 i).Perm cur := swapL_perm (by omega) hi
  have hyl : ys.length + 1 = cur.length := by
    have := congrArg List.length hsw; rw [swapL_length] at this; simp at this; omega
  have e20' : g' 20 = off (reg m0 .rdi) (8 * pre.length) := (gk 20 (by simp)).trans e20
  have hP : Part UsizeAt 8 Le rt S L σ xs m0 eq g' st'.data σc pre (cur.getD i default) ys ys := by
    refine ⟨hrtf hrt, (Coarsen.df_leaf hm).trans hdf, ?_, by rw [← hsw]; exact hmem, ?_, ?_, ?_,
      fun he y hy => hlow he y ?_, e20', ?_, by omega⟩
    · show 0 < L ∧ (g' 22).toNat < 2 ^ 32 ∧ (g' 22).toNat ≤ L - 1
      rw [gk 22 (by simp)]; exact hlim
    · rw [← hsw]; exact (hsp.append_left pre).trans hperm
    · rw [← hsw]; exact QsL.Done.perm hdone hsp
    · rw [gk 23 (by simp), ← hsw]; exact QsL.AncOk.perm hanc hsp
    · exact hsp.subset (by rw [hsw]; exact List.mem_cons_of_mem _ hy)
    · rw [gk 21 (by simp), e21, hyl]
  have hreg := regs_ok (B := psc eq) (g' := g') hpre (ps_regions eq h18 e20') (fun κ hκ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
      rcases hκ with rfl | rfl
      · trivial
      · exact ⟨by decide, by omega⟩)
    (fun r κ h => by
      rw [show (psc eq).born = [2] by cases eq <;> rfl]
      rcases r with _ | _ | r <;> simp at h <;> subst h <;> simp [RK.born])
    (by simp [RK.Dis])
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hlo (by cases eq <;> rfl) (by cases eq <;> rfl) h17 hreg.1 hreg.2
    (fun q hq => ?_) (fun q hq => by rw [show (psc eq).bounds = [] by cases eq <;> rfl] at hq; cases hq)
    ⟨σc, pre, _, ys, hP⟩
  rw [show (psc eq).aliases = [(.var 20, 2, 0)] by cases eq <;> rfl, List.mem_singleton] at hq
  subst hq
  show g' 20 = _
  rw [Env.base_eq (show ((psc eq).regions g')[2]? = some (g' 20, 16) by cases eq <;> rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- Where the pivot's swap goes: a partition's start, ghost 21 kept. -/
def PsNext (k S L : Nat) (rt : Runtime) (σ : RtState) (xs : List Nat) (m0 : MachineData) (n : BitVec 64)
    (st : MachineState) : Prop :=
  ∃ eq g', AtQ 8 F k S σ xs m0 (psc eq) (PPs rt S L σ xs m0 eq) g' st ∧ g' 21 = n

omit [Host] in
theorem limOf_an (b z : Bool) : ∀ q ∈ limOf (an b z), (q.1 = 0 ∧ q.2.2 ≤ F) ∨
    ((q.1 = 2 ∨ q.1 = rpv z) ∧ q.2.2 ≤ 8) := by
  cases b <;> cases z <;> decide

omit [Host] in
theorem limOf_pz (z : Bool) : ∀ q ∈ limOf (pz z), (q.1 = 0 ∧ q.2.2 ≤ F) ∨ ((q.1 = 2 ∨ q.1 = rpv z) ∧ q.2.2 ≤ 8) := by
  cases z <;> decide

/-- The pivot's swap's regions: `v[0]` region 2, the pivot region `rpv z`. -/
theorem piv_regs {B : Cut2} {b z : Bool} (hB : B = an b z ∨ B = pz z) (hA : AtQ 8 F k S σ xs m0 B P g st)
    {pre : List Nat} {i : Nat} (e20 : g 20 = off (reg m0 .rdi) (8 * pre.length))
    (e24 : g 24 = BitVec.ofNat 64 (8 * i)) (hz : z = true ↔ i = 0) :
    (B.envAt k g st.data).regions[2]? = some (off (reg m0 .rdi) (8 * pre.length), 8) ∧
      (B.envAt k g st.data).regions[rpv z]? = some (off (reg m0 .rdi) (8 * (pre.length + i)), 8) := by
  have r2 : (B.envAt k g st.data).regions[2]? = some (g 20, 8) := by
    rcases hB with rfl | rfl <;> cases z <;> cases b <;> rfl
  refine ⟨by rw [r2, e20], ?_⟩
  cases z
  · have r3 : (B.envAt k g st.data).regions[3]? = some (g 29, 8) := by
      rcases hB with rfl | rfl <;> cases b <;> rfl
    have hal := hA.m.aliases pvA 3 0 (by rcases hB with rfl | rfl <;> cases b <;> rfl)
    rw [Env.base_eq r3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, pvA, add64, ev_add] at hal
    show (B.envAt k g st.data).regions[3]? = _
    rw [r3, ← hal]
    show some (g 20 + g 24, 8) = _
    rw [e20, e24, off, off, addr_add, Nat.mul_add]
  · have : i = 0 := hz.mp rfl
    subst this
    show (B.envAt k g st.data).regions[2]? = _
    rw [r2, e20, Nat.add_zero]

/-- **The ancestor test**: the pivot `cur[i]` against the ancestor pivot, swapped to `v[0]`; at most it, to the
equal partition's start, else to the other's. -/
theorem an_step (hp : Placed code k) (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {b z : Bool}
    (hA : AtQ 8 F k S σ xs m0 (an b z) (PPv rt S L σ xs m0 b z) g st) :
    Eventually (step1 Host.exe) (PsNext k S L rt σ xs m0 (g 21)) st := by
  obtain ⟨hdf, h33, hlim, σc, pre, cur, i, hrt, hloop, hi, e24, ha, -, hz⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := wAn b z
  have hlb := len_bound hpre
  have hlen : pre.length + cur.length = xs.length := by simpa using hloop.2.1.length_eq
  have hc33 : 33 ≤ cur.length := by
    rw [hloop.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33; exact h33
  set EE := (an b z).envAt k g st.data with hEE
  obtain ⟨rA, rB⟩ := piv_regs (.inl rfl) hA hloop.2.2.2.1 e24 hz
  -- the ancestor pivot, at most every element of `cur`
  obtain ⟨pa, hpa, hple⟩ := Qs.anc_elem usizeAt_local usizeAt_mapped hpre hrt hloop ha
  have rC : EE.regions[ranc z]? = some (g 23, 8) := by cases b <;> cases z <;> rfl
  have lC := Coarsen.load_usize rC (off := 0) (v := pa) (by rw [BitVec.add_zero]; exact hpa)
  have hx := (ElemsAt.append.mp hloop.1).2 i hi
  rw [off, off, addr_add, ← Nat.mul_add, ← off] at hx
  have lB := Coarsen.load_usize rB (off := 0) (v := cur[i]) (by rw [BitVec.add_zero]; exact hx)
  have hcmp : (ancC z).eval EE = decide (pa < cur[i]) := by
    rw [ancC, ev_ult, show (Sym.load (ranc z) 0 8).eval EE = _ from lC, show (Sym.load (rpv z) 0 8).eval EE = _ from lB,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpa.1, Nat.mod_eq_of_lt hx.1]
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold anOk at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold anOk at h
  cases hst : lf.stop with
  | «at» i0 =>
    rw [hst] at h hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    have go : ∀ eq, i0 = (psc eq).i → swEdge (an b z) (psc eq) (rpv z) lf = true →
        (eq = true → ∀ y ∈ cur, cur.getD i default ≤ y) → PsNext k S L rt σ xs m0 (g 21) st' := by
      intro eq hi0 he hlow
      simp only [swEdge, Bool.and_eq_true] at he
      obtain ⟨⟨hok, hkp⟩, hW⟩ := he
      refine ⟨eq, _, to_ps hpre hS hA cut_rs0 cut_rs1 (by cases b <;> cases z <;> rfl) cut_dirty' hm
        (by rw [hpc, hi0]) hok hkp hW (limOf_an b z) hdf hrt hloop hc33 hlim hi rA rB hlow, ?_⟩
      exact keeps_g hkp (by simp)
    rcases h with ⟨⟨hi0, hct⟩, he⟩ | ⟨⟨hi0, hct⟩, he⟩
    · exact .done _ (go false hi0 he (fun h => by cases h))
    · have hle : cur[i] ≤ pa := by
        have := QsL.condB_eval hc hct
        rw [hcmp] at this
        simpa using this
      exact .done _ (go true hi0 he fun _ y hy => by rw [getD_eq hi]; exact Nat.le_trans hle (hple y hy))
  | _ => rw [hst] at h; exact absurd h (by simp)

/-- **The pivot's swap without an ancestor pivot**: the pivot `cur[i]` swapped to `v[0]`, to the partition by `<`. -/
theorem pz_step (hp : Placed code k) (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {z : Bool}
    (hA : AtQ 8 F k S σ xs m0 (pz z) (PPz rt S L σ xs m0 z) g st) :
    Eventually (step1 Host.exe) (PsNext k S L rt σ xs m0 (g 21)) st := by
  obtain ⟨hdf, h33, hlim, σc, pre, cur, i, hrt, hloop, hi, e24, -, hz⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := wPz z
  have hlb := len_bound hpre
  have hc33 : 33 ≤ cur.length := by
    have hlen : pre.length + cur.length = xs.length := by simpa using hloop.2.1.length_eq
    rw [hloop.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33; exact h33
  obtain ⟨rA, rB⟩ := piv_regs (b := false) (.inr rfl) hA hloop.2.2.2.1 e24 hz
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold pzOk at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold pzOk at h
  cases hst : lf.stop with
  | «at» i0 =>
    rw [hst] at h hpc
    simp only [Bool.and_eq_true, beq_iff_eq, swEdge] at h
    obtain ⟨hi0, ⟨hok, hkp⟩, hW⟩ := h
    exact .done _ ⟨false, _, to_ps hpre hS hA cut_rs0 cut_rs1 (by cases z <;> rfl) cut_dirty' hm
      (by rw [hpc, hi0]; rfl) hok hkp hW (limOf_pz z) hdf hrt hloop hc33 hlim hi rA rB (fun h => by cases h),
      keeps_g hkp (by simp)⟩
  | _ => rw [hst] at h; exact absurd h (by simp)

/-! ## The partition's start -/

section
variable [Kraken.Labels] {E : Env}

omit [Host] in
theorem ev_end {n : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 21) (.lit 8))).eval E = E.vars 20 + BitVec.ofNat 64 (8 * n) := by
  rw [ev_add, ev_idx8 (E := E) (a := .var 21) h21]; rfl

omit [Host] in
theorem ev_end8 {n : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 (n + 1)) :
    end8.eval E = E.vars 20 + BitVec.ofNat 64 (8 * n) := by
  rw [end8, ev_add, ev_end h21, ev_lit, BitVec.add_comm, show 8 * (n + 1) = 8 * n + 8 by ring]
  exact offm8 _ _

end

omit [Host] in
/-- The partition's first turn's facts. -/
theorem q1_of {g' : Nat → BitVec 64} {n : Nat} (h32 : 32 ≤ n) (e31 : g' 31 = g' 20 + BitVec.ofNat 64 8)
    (e44 : g' 44 = g' 20 + BitVec.ofNat 64 16) (e35 : g' 35 = g' 20 + BitVec.ofNat 64 (8 * n)) : Q1 g' 0 n :=
  ⟨by omega, e35, by rw [e44, e31, BitVec.add_assoc]; rfl⟩

/-- **A partition's start**: the count `0`, the gap `v[1]`, its element the copy, into the first turn. -/
theorem ps_step (hp : Placed code k) (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {eq : Bool}
    (hA : AtQ 8 F k S σ xs m0 (psc eq) (PPs rt S L σ xs m0 eq) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtQ 8 F k S σ xs m0 (tc eq .t1 true)
      (PT rt S L σ xs m0 eq .t1 true) g' st' ∧ g' 21 = g 21) st := by
  obtain ⟨σc, pre, p, ys, hP⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := wPs eq
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen := part_len hP
  have hbig := hP.big
  set E0 := (psc eq).envAt k g st.data with hE0
  have e21 : E0.vars 21 = BitVec.ofNat 64 (ys.length + 1) := hP.n
  have t20 : (g 20).toNat = (reg m0 .rdi).toNat + 8 * pre.length := by
    rw [hP.v, off, toNat_add_ofNat _ _ (by omega)]
  have hv : ∀ a, a ≤ 8 * (ys.length + 1) → (g 20).toNat + a < 2 ^ 64 := fun a ha => by omega
  have e8 : end8.eval E0 = g 20 + BitVec.ofNat 64 (8 * ys.length) := ev_end8 e21
  have e16 : (Sym.bin .add .W64 (.var 20) (.lit 16)).eval E0 = g 20 + BitVec.ofNat 64 16 := ev_add _ _
  have hc4 : c4.eval E0 = false := by
    rw [c4, ev_not, ev_ult, e16, e8, toNat_add_ofNat _ _ (hv _ (by omega)), toNat_add_ofNat _ _ (hv _ (by omega))]
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    omega
  have r2 : E0.regions[2]? = some (g 20, 16) := by cases eq <;> rfl
  have hpx : UsizeAt st.data.dmem (g 20 + BitVec.ofNat 64 0) p := by
    rw [BitVec.add_zero, hP.v]; exact elem_p hP.mem
  have hyx : UsizeAt st.data.dmem (g 20 + BitVec.ofNat 64 8) (ys.getD 0 0) := by
    have := elem_M hP.mem (r := 0) (by omega)
    rw [hP.v, off, addr_add]
    rw [show 8 * pre.length + 8 = 8 * (pre.length + 1 + 0) by ring]
    exact this
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold psOk at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold psOk at h
  cases hst : lf.stop with
  | «at» i0 =>
    rw [hst] at h hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h4 | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi0, hok⟩, hkp⟩, s30⟩, s34⟩, s33⟩, s37⟩, s44⟩, s35⟩, s31⟩, hem⟩
    · have := QsL.condB_eval hc h4
      rw [hc4] at this
      cases this
    set B := tc eq .t1 true with hB
    set g' := gOf (σOf B lf.S) E0 with hg'
    have gk : ∀ j ∈ [20, 21, 22, 23], g' j = g j := fun j hj => keeps_g hkp hj
    have ev : ∀ {j} {y : Sym}, sv (σOf B lf.S) j = y → g' j = y.eval E0 := fun h => by
      show (sv _ _).eval E0 = _; rw [h]
    have hmem0 : lf.S.mem = [] := List.isEmpty_iff.mp hem
    have hw0 : writesWithin lf.S [(0, 0, F)] = true := by unfold writesWithin; rw [hmem0]; rfl
    have hfr : ∀ q ∈ [(0, 0, F)], q.1 = 0 ∧ q.2.2 ≤ F := fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩
    have hA0 : (psc eq).rs[0]? = some (17, F + 8) := by cases eq <;> rfl
    have hAd : ∀ q ∈ (psc eq).dirty, q = (0, 0, F) := by cases eq <;> exact cut_dirty'
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw0 fun q hq => .inl (hfr q hq)
    have hmem := leaf_keep usizeAt_local hpre hS hA hA0 hm hw0 hfr hP.perm.length_eq hP.mem
    have g20 : g' 20 = g 20 := gk 20 (by simp)
    have hP' : Part UsizeAt 8 Le rt S L σ xs m0 eq g' st'.data σc pre p ys ys :=
      ⟨hrtf hP.now, (Coarsen.df_leaf hm).trans hP.df, by
        show 0 < L ∧ (g' 22).toNat < 2 ^ 32 ∧ (g' 22).toNat ≤ L - 1
        rw [gk 22 (by simp)]; exact hP.lim, hmem, hP.perm, hP.done, by rw [gk 23 (by simp)]; exact hP.anc,
        hP.low, g20.trans hP.v, (gk 21 (by simp)).trans hP.n, hbig⟩
    have e31 : g' 31 = g' 20 + BitVec.ofNat 64 8 := by
      rw [ev s31, ev_add, e16, ev_lit, g20, m8]; exact offm8 _ 8
    have e44 : g' 44 = g' 20 + BitVec.ofNat 64 16 := by rw [ev s44, e16, g20]
    have hT : TurnU rt S L σ xs m0 eq g' st'.data σc pre p ys ys 0 0 :=
      ⟨hP', cyc_init _ (by omega), by rw [ev s33]; exact Coarsen.load_usize r2 hpx,
        by rw [ev s37]; exact Coarsen.load_usize r2 hyx, hyx.1, by rw [ev s34, ev_add, g20]; rfl, e31,
        by rw [ev s30]; rfl⟩
    have hl : LimOk 8 F xs m0 (psc eq) g (limOf (psc eq)) := by
      rw [show limOf (psc eq) = [(0, 0, F), (2, 0, 16)] by cases eq <;> decide]
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨rfl, le_rfl⟩
      · exact .inr ⟨_, _, r2, le_rfl, 8 * pre.length, by omega, by rw [hP.v]⟩
    have h44 : g' 44 = g' 31 + BitVec.ofNat 64 8 := by rw [e44, e31, BitVec.add_assoc]; rfl
    have e35 : g' 35 = g' 20 + BitVec.ofNat 64 (8 * ys.length) := by rw [ev s35, e8, g20]
    refine .done _ ⟨g', to_turn hpre hS hA hA0 (by cases eq <;> rfl) (by cases eq <;> rfl) hAd hm
      (by rw [hpc, hi0]) hok hl hT (by rw [ite_f (by decide)]; omega) (by simp)
      (fun h => by cases h) (fun _ => h44) (q1_of hbig e31 e44 e35), gk 21 (by simp)⟩
  | _ => rw [hst] at h; exact absurd h (by simp)

end

end

end ProverAsm.Bus.X64.Sort.QsU
