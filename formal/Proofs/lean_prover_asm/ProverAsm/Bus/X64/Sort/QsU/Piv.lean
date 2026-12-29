module

public import ProverAsm.Bus.X64.Sort.QsU.TurnStep
public import ProverAsm.Bus.X64.Sort.QsP.Facts

/-!
# `quicksort<usize>`: the cuts' regions and the pivot's cuts

A region of a cut beyond the frame is one of `RK`: the GOT slot, `m` elements of the slice from `j`, or the entry's
ancestor pivot. `regs_ok`: regions of `RK`s pairwise apart (`RK.Dis`) are `RegOk`, born just when of the slice, and
apart. `to_piv`: a leaf that writes only the frame, from the loop's state, into a cut with the pivot chosen;
`into_an`, `into_pz`: into the ancestor test and the pivot's swap without an ancestor pivot.
-/

namespace ProverAsm.Bus.X64.Sort.QsU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open QsL (σOf limOf)

set_option Elab.async false

@[expose] public section

/-- A region of a cut beyond the frame: the GOT slot, `m` elements of the slice from `j`, the entry's ancestor
pivot. -/
inductive RK
  | got
  | el (j m : Nat)
  | anc

namespace RK

/-- The region's address. -/
def addr [Kraken.Labels] (m0 : MachineData) : RK → BitVec 64
  | got => gotAddr "memcpy"
  | el j _ => off (reg m0 .rdi) (8 * j)
  | anc => reg m0 .rdx

/-- The region's size. -/
def size : RK → Nat
  | el _ m => 8 * m
  | _ => 8

/-- Born: a part of the slice. -/
def born : RK → Bool
  | el _ _ => true
  | _ => false

/-- The region exists: elements of the slice, or the entry's ancestor pivot given. -/
def Ok (xs : List Nat) (m0 : MachineData) : RK → Prop
  | got => True
  | el j m => 0 < m ∧ j + m ≤ xs.length
  | anc => reg m0 .rdx ≠ 0 ∧ ∃ p, UsizeAt m0.dmem (reg m0 .rdx) p

/-- Two regions apart: elements that do not overlap, or regions of two kinds. -/
def Dis : RK → RK → Prop
  | el j m, el j' m' => j + m ≤ j' ∨ j' + m' ≤ j
  | got, got => False
  | anc, anc => False
  | _, _ => True

theorem Dis.symm {a b : RK} (h : Dis a b) : Dis b a := by
  match a, b, h with
  | el _ _, el _ _, h => simp only [Dis] at h ⊢; omega
  | got, got, h | anc, anc, h => exact False.elim h
  | got, el _ _, _ | got, anc, _ | el _ _, got, _ | el _ _, anc, _ | anc, got, _ | anc, el _ _, _ => trivial

end RK

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}

/-- The entry's ancestor pivot is apart from the slice. -/
theorem anc_sl (hpre : Pre rt S L σ xs m0) (h0 : reg m0 .rdx ≠ 0) :
    Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) 8 :=
  List.rel_of_pairwise_cons (hpre.1.2.2.1 h0).2 (List.mem_singleton_self _)

/-- **The entry's ancestor pivot** as a region: outside the outer memory and the stack, data memory. -/
theorem anc_regOk (hpre : Pre rt S L σ xs m0) {B : Cut2} {r : Nat} (hr : r ∉ B.born) (ha0 : reg m0 .rdx ≠ 0)
    {p : Nat} (hp : UsizeAt m0.dmem (reg m0 .rdx) p) : RegOk 8 F S σ xs m0 B r (reg m0 .rdx) 8 := by
  obtain ⟨hall, -⟩ := hpre.1.2.2.1 ha0
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := hall _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hsl := anc_sl hpre ha0
  have hend := slice_end hpre.1.1
  simp only at hnw hap hown
  unfold NoWrap at hnw
  unfold Apart at hap hsl
  rw [rsp_sub hS0] at hap
  refine ⟨by decide, hnw, fun h => absurd h hr, fun _ i hi => ?_⟩
  have ha : (reg m0 .rdx + BitVec.ofNat 64 i).toNat = (reg m0 .rdx).toNat + i := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun h => ?_, usizeAt_mapped _ _ _ hp i hi, fun h => ?_⟩
  · rcases h with h | h | h
    · exact hown i hi h
    · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha] at h; omega
    · rw [inRange_iff (by omega), ha] at h; omega
  · unfold scratchRet at h
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha] at h; omega

/-- A region of `RK` is `RegOk`, born just when of the slice. -/
theorem RK.regOk (hpre : Pre rt S L σ xs m0) {κ : RK} (hκ : κ.Ok xs m0) {B : Cut2} {r : Nat}
    (hb : r ∈ B.born ↔ κ.born = true) : RegOk 8 F S σ xs m0 B r (κ.addr m0) κ.size := by
  cases κ with
  | got => exact got_regOk hpre fun h => by simp [RK.born] at hb; exact hb h
  | el j m =>
    obtain ⟨hm, hj⟩ := hκ
    exact regOk_of_sl hpre ⟨8 * j, by show 8 * j + 8 * m ≤ 8 * xs.length; omega, rfl⟩ (by show 0 < 8 * m; omega)
      (hb.mpr rfl)
  | anc =>
    obtain ⟨h0, p, hp⟩ := hκ
    exact anc_regOk hpre (fun h => by simp [RK.born] at hb; exact hb h) h0 hp

/-- Two regions of `RK` that `RK.Dis` says apart are. -/
theorem RK.apart (hpre : Pre rt S L σ xs m0) {κ κ' : RK} (h : κ.Ok xs m0) (h' : κ'.Ok xs m0) (hd : RK.Dis κ κ') :
    Apart (κ.addr m0) κ.size (κ'.addr m0) κ'.size := by
  have hend := slice_end hpre.1.1
  have sym : ∀ {a n b m}, Apart a n b m → Apart b m a n := fun h => Or.symm h
  have elA : ∀ j m, 0 < m ∧ j + m ≤ xs.length → (off (reg m0 .rdi) (8 * j)).toNat = (reg m0 .rdi).toNat + 8 * j :=
    fun j m hj => by rw [off, toNat_add_ofNat _ _ (by omega)]
  have elG : ∀ j m, 0 < m ∧ j + m ≤ xs.length → Apart (gotAddr "memcpy") 8 (off (reg m0 .rdi) (8 * j)) (8 * m) :=
    fun j m hj => got_apart_sl hpre (by omega) ⟨8 * j, by omega, rfl⟩
  have elN : ∀ j m, 0 < m ∧ j + m ≤ xs.length → reg m0 .rdx ≠ 0 →
      Apart (off (reg m0 .rdi) (8 * j)) (8 * m) (reg m0 .rdx) 8 := fun j m hj h0 => by
    have hsl := anc_sl hpre h0
    unfold Apart at hsl ⊢
    rw [elA j m hj]
    omega
  match κ, κ', h, h', hd with
  | .got, .el j m, _, h', _ => exact elG j m h'
  | .got, .anc, _, h', _ => exact got_apart_anc hpre h'.1
  | .el j m, .got, h, _, _ => exact sym (elG j m h)
  | .el j m, .el j' m', h, h', hd =>
    show Apart (off _ (8 * j)) (8 * m) (off _ (8 * j')) (8 * m')
    unfold Apart; rw [elA _ _ h, elA _ _ h']; simp only [RK.Dis] at hd; omega
  | .el j m, .anc, h, h', _ => exact elN j m h h'.1
  | .anc, .got, h, _, _ => exact sym (got_apart_anc hpre h.1)
  | .anc, .el j m, h, h', _ => exact sym (elN j m h' h.1)
  | .got, .got, _, _, hd => exact False.elim hd
  | .anc, .anc, _, _, hd => exact False.elim hd

/-- **A cut's regions** beyond the frame, of `RK`s pairwise apart: `RegOk`, and apart. -/
theorem regs_ok (hpre : Pre rt S L σ xs m0) {B : Cut2} {g' : Nat → BitVec 64} {ks : List RK}
    (hrs : B.regions g' = (g' 17, F + 8) :: ks.map fun κ => (κ.addr m0, κ.size)) (hok : ∀ κ ∈ ks, κ.Ok xs m0)
    (hborn : ∀ r (κ : RK), ks[r]? = some κ → (r + 1 ∈ B.born ↔ κ.born = true)) (hdis : ks.Pairwise RK.Dis) :
    (∀ r, 1 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → RegOk 8 F S σ xs m0 B r b n) ∧
    (∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (B.regions g')[r]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) := by
  have get : ∀ r b n, 1 ≤ r → (B.regions g')[r]? = some (b, n) →
      ∃ κ, ks[r - 1]? = some κ ∧ b = κ.addr m0 ∧ n = κ.size := fun r b n hr h => by
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [hrs, List.getElem?_cons_succ, List.getElem?_map] at h
    cases hk : ks[r]? with
    | none => rw [hk] at h; cases h
    | some κ =>
      rw [hk] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      exact ⟨κ, by simpa using hk, rfl, rfl⟩
  have mem : ∀ {r κ}, ks[r]? = some κ → κ ∈ ks := fun h => List.mem_of_getElem? h
  refine ⟨fun r hr b n hb => ?_, fun r r2 b n b2 n2 hr hr2 hne hb hb2 _ => ?_⟩
  · obtain ⟨κ, hk, rfl, rfl⟩ := get r b n hr hb
    exact RK.regOk hpre (hok κ (mem hk)) (by have := hborn (r - 1) κ hk; rwa [Nat.sub_add_cancel hr] at this)
  · obtain ⟨κ, hk, rfl, rfl⟩ := get r b n hr hb
    obtain ⟨κ2, hk2, rfl, rfl⟩ := get r2 b2 n2 hr2 hb2
    have hd : RK.Dis κ κ2 := by
      have hl1 : r - 1 < ks.length := (List.getElem?_eq_some_iff.mp hk).1
      have hl2 : r2 - 1 < ks.length := (List.getElem?_eq_some_iff.mp hk2).1
      have e1 : ks[r - 1] = κ := (List.getElem?_eq_some_iff.mp hk).2
      have e2 : ks[r2 - 1] = κ2 := (List.getElem?_eq_some_iff.mp hk2).2
      rcases Nat.lt_or_gt_of_ne (show r - 1 ≠ r2 - 1 by omega) with h | h
      · have := List.pairwise_iff_getElem.mp hdis _ _ hl1 hl2 h
        rwa [e1, e2] at this
      · have := List.pairwise_iff_getElem.mp hdis _ _ hl2 hl1 h
        rw [e1, e2] at this
        exact this.symm
    exact RK.apart hpre (hok κ (mem hk)) (hok κ2 (mem hk2)) hd

end

/-! ## The pivot's cuts -/

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A leaf to a pivot's cut** that writes only the frame: the loop's state kept, the pivot element `i` of `cur`
(ghost 24), the limit decremented. -/
theorem to_piv (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ 8 F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {B : Cut2} (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ' A B 2 Sy lim = true)
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ F) (hdf : st.data.df = false) {σc : RtState} {pre cur : List Nat}
    (hrt : RtNow 8 rt S σ xs m0 σc st.data) (hloop : Loop UsizeAt 8 Le xs m0 g st.data pre cur)
    (h33 : 33 ≤ cur.length) (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17)
    (h20 : gOf σ' (A.envAt k g st.data) 20 = g 20) (h21 : gOf σ' (A.envAt k g st.data) 21 = g 21)
    (h23 : gOf σ' (A.envAt k g st.data) 23 = g 23) (hlim : Lim1 L (gOf σ' (A.envAt k g st.data))) {i : Nat}
    (hi : i < cur.length) (h24 : gOf σ' (A.envAt k g st.data) 24 = BitVec.ofNat 64 (8 * i))
    {Q : List Nat → List Nat → Nat → Prop} (hQ : Q pre cur i) (hB0 : B.rs[0]? = some (17, F + 8))
    (hBd : B.dirty = [(0, 0, F)])
    (hreg : ∀ r, 1 ≤ r → ∀ b n, (B.regions (gOf σ' (A.envAt k g st.data)))[r]? = some (b, n) →
      RegOk 8 F S σ xs m0 B r b n)
    (hap : ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (B.regions (gOf σ' (A.envAt k g st.data)))[r]? = some (b, n) →
      (B.regions (gOf σ' (A.envAt k g st.data)))[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = []) :
    AtQ 8 F k S σ xs m0 B (Piv UsizeAt 8 Le rt S L σ xs m0 Q) (gOf σ' (A.envAt k g st.data)) st' := by
  obtain ⟨hv, hperm, hdone, e20, e21, hanc⟩ := hloop
  have hw := ww_of_edgeOk2 hok
  have hlim' : LimOk 8 F xs m0 A g lim := fun q hq => .inl (hl q hq)
  obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw hlim'
  have hv' := leaf_keep usizeAt_local hpre hS hA hA0 hm hw hl hperm.length_eq hv
  have hlb := len_bound hpre
  have hl := hperm.length_eq
  simp only [List.length_append] at hl
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hlim' hB0 hBd h17 hreg hap hal
    (fun q hq => by rw [hbd] at hq; cases hq)
    ⟨(Coarsen.df_leaf hm).trans hdf, ?_, hlim, σc, pre, cur, i, hrtf hrt,
      ⟨hv', hperm, hdone, h20.trans e20, h21.trans e21, by rw [h23]; exact hanc⟩, hi, h24, hQ⟩
  rw [h21, e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h33

omit [Host] in
theorem an_born (b z : Bool) :
    (an b z).born = (if z then [2] else [2, 3]) ++ (if b then [if z then 3 else 4] else []) := by
  cases b <;> cases z <;> rfl

omit [Host] in
theorem an_aliases (b z : Bool) : (an b z).aliases =
    [(.var 20, 2, 0), (pvA, if z then 2 else 3, 0), (.var 23, if z then 3 else 4, 0)] := by
  cases b <;> cases z <;> rfl

omit [Host] in
theorem pz_born (z : Bool) : (pz z).born = if z then [2] else [2, 3] := by cases z <;> rfl

omit [Host] in
theorem pz_aliases (z : Bool) : (pz z).aliases = [(.var 20, 2, 0), (pvA, if z then 2 else 3, 0)] := by
  cases z <;> rfl

/-- The pivot's regions: `v[0]`, the pivot unless it is `v[0]`. -/
def pivK (pl i : Nat) (z : Bool) : List RK := [.el pl 1] ++ (if z then [] else [.el (pl + i) 1])

/-- The ancestor pivot's region: the last of `pre` (`b`), or the entry's. -/
def ancK (pl : Nat) (b : Bool) : RK := if b then .el (pl - 1) 1 else .anc

omit [Host] in
theorem an_regions [Kraken.Labels] {b z : Bool} {g' : Nat → BitVec 64} {pl i : Nat}
    (e18 : g' 18 = gotAddr "memcpy") (e20 : g' 20 = off (reg m0 .rdi) (8 * pl))
    (e29 : z = false → g' 29 = off (reg m0 .rdi) (8 * (pl + i)))
    (e23 : g' 23 = (ancK pl b).addr m0) :
    (an b z).regions g' = (g' 17, F + 8) :: ([RK.got] ++ pivK pl i z ++ [ancK pl b]).map
      fun κ => (κ.addr m0, κ.size) := by
  have h23 : ((ancK pl b).addr m0, (ancK pl b).size) = (g' 23, 8) := by
    rw [e23]; cases b <;> rfl
  cases z
  · show [(g' 17, F + 8), (g' 18, 8), (g' 20, 8), (g' 29, 8), (g' 23, 8)] = _
    simp only [pivK, List.map_append, List.map_cons, List.map_nil, h23]
    rw [e18, e20, e29 rfl]; rfl
  · show [(g' 17, F + 8), (g' 18, 8), (g' 20, 8), (g' 23, 8)] = _
    simp only [pivK, List.map_append, List.map_cons, List.map_nil, h23]
    rw [e18, e20]; rfl

omit [Host] in
theorem pz_regions [Kraken.Labels] {z : Bool} {g' : Nat → BitVec 64} {pl i : Nat}
    (e18 : g' 18 = gotAddr "memcpy") (e20 : g' 20 = off (reg m0 .rdi) (8 * pl))
    (e29 : z = false → g' 29 = off (reg m0 .rdi) (8 * (pl + i))) :
    (pz z).regions g' = (g' 17, F + 8) :: ([RK.got] ++ pivK pl i z).map fun κ => (κ.addr m0, κ.size) := by
  cases z
  · show [(g' 17, F + 8), (g' 18, 8), (g' 20, 8), (g' 29, 8)] = _
    rw [e18, e20, e29 rfl]; rfl
  · show [(g' 17, F + 8), (g' 18, 8), (g' 20, 8)] = _
    rw [e18, e20]; rfl

omit [Host] in
/-- The pivot's regions apart: `v[0]` and the pivot `v[i]`, `i ≠ 0`, after the ancestor pivot. -/
theorem piv_dis {pl i : Nat} {z : Bool} (hz : z = true ↔ i = 0) {b : Bool} (hb : b = true → 0 < pl) :
    ([RK.got] ++ pivK pl i z ++ [ancK pl b]).Pairwise RK.Dis := by
  have hi : z = false → 0 < i := fun h => by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [← hz] at h0; rw [h0] at h; cases h
    · exact h0
  cases z <;> cases b <;>
    simp [pivK, ancK, RK.Dis] <;> first | omega | (have := hi rfl; omega) | (have := hb rfl; omega) |
      (have := hi rfl; have := hb rfl; omega)

omit [Host] in
theorem pz_dis {pl i : Nat} {z : Bool} (hz : z = true ↔ i = 0) : ([RK.got] ++ pivK pl i z).Pairwise RK.Dis := by
  have hi : z = false → 0 < i := fun h => by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [← hz] at h0; rw [h0] at h; cases h
    · exact h0
  cases z <;> simp [pivK, RK.Dis]
  have := hi rfl; omega

/-- The pivot's cut's ghosts from an edge after the pivot's choice: `v`, `n`, the ancestor pivot kept, the limit
decremented, the GOT slot. -/
structure PivG (g g' : Nat → BitVec 64) (L : Nat) : Prop where
  e17 : g' 17 = g 17
  e18 : g' 18 = gotAddr "memcpy"
  e20 : g' 20 = g 20
  e21 : g' 21 = g 21
  e23 : g' 23 = g 23
  lim : Lim1 L g'

/-- **An edge after the pivot's choice** (`σPiv`) into `B`: its ghosts. -/
theorem pivG_of (hA : AtQ 8 F k S σ xs m0 A P g st) (hA1 : A.rs[1]? = some (18, 8)) (hAl : A.labels = labels0)
    {B : Cut2} (hB1 : B.rs[1]? = some (18, 8)) (hBl : B.labels = labels0) {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 (σOf B Sy) A B 2 Sy lim = true) {piv : Sym → Bool}
    (hσ : QsL.σPiv (σOf B Sy) piv = true) (hL : Lim L g) (hz : 0 < (g 22).toNat) :
    PivG g (gOf (σOf B Sy) (A.envAt k g st.data)) L := by
  obtain ⟨t20, t21, t22, t23, -⟩ := QsL.σPiv_parts hσ
  have gg : ∀ j, sv (σOf B Sy) j = .var j → gOf (σOf B Sy) (A.envAt k g st.data) j = g j := fun j h => by
    show (sv _ j).eval _ = _; rw [h]; rfl
  obtain ⟨hL1, hL2⟩ := hL
  have h22 := QsL.ev_dec22 (E := A.envAt k g st.data) t22 hL1 hz
  refine ⟨gg 17 (QsL.sv_low2 hok (by decide)), got_keep hA hA1 hAl hok hB1 hBl, gg 20 t20, gg 21 t21, gg 23 t23,
    ?_⟩
  show 0 < L ∧ ((sv _ 22).eval _).toNat < 2 ^ 32 ∧ ((sv _ 22).eval _).toNat ≤ L - 1
  rw [h22]
  change 0 < L ∧ (g 22).toNat - 1 < 2 ^ 32 ∧ (g 22).toNat - 1 ≤ L - 1
  omega

omit [Host] in
/-- The ancestor pivot `a ≠ 0` of the loop over `cur` after `pre`: the last of `pre` (`b`), or the entry's. -/
theorem anc_of [Kraken.Labels] {a : BitVec 64} {pre cur : List Nat} (h : AncOk UsizeAt 8 Le m0 a pre cur)
    (ha : a ≠ 0) (hlen : pre.length + cur.length = xs.length) {b : Bool} (hb : b = true ↔ pre ≠ []) :
    a = (ancK pre.length b).addr m0 ∧ (ancK pre.length b).Ok xs m0 ∧ (b = true → 0 < pre.length) := by
  rcases h with h0 | ⟨hpre0, h1, h2, p, hp, -⟩ | ⟨hne, h1⟩
  · exact absurd h0 ha
  · obtain rfl : b = false := by
      cases b
      · rfl
      · exact absurd hpre0 (hb.mp rfl)
    exact ⟨h1, ⟨by rw [← h1]; exact h2, p, by rw [← h1]; exact hp⟩, fun h => by cases h⟩
  · obtain rfl : b = true := hb.mpr hne
    have := List.length_pos_of_ne_nil hne
    exact ⟨h1, ⟨by decide, by omega⟩, fun _ => this⟩

/-- **A leaf into the ancestor test** `an b z` from the loop's state, the pivot `cur[i]`: `b` the ancestor pivot the
last of `pre`, `z` the pivot `v[0]`. -/
theorem into_an (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ 8 F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hA1 : A.rs[1]? = some (18, 8)) (hAl : A.labels = labels0)
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {b z : Bool}
    (hpc : st'.pc = Host.addrOf (k + (an b z).i)) {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 (σOf (an b z) Sy) A (an b z) 2 Sy lim = true) (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ F)
    {piv : Sym → Bool} (hσ : QsL.σPiv (σOf (an b z) Sy) piv = true)
    (h29 : QsL.al29 (an b z) (σOf (an b z) Sy) = true) (hdf : st.data.df = false) {σc : RtState}
    {pre cur : List Nat} (hrt : RtNow 8 rt S σ xs m0 σc st.data) (hloop : Loop UsizeAt 8 Le xs m0 g st.data pre cur)
    (h33 : 33 ≤ cur.length) (hL : Lim L g) (hz0 : 0 < (g 22).toNat) {i : Nat} (hi : i < cur.length)
    (h24 : (sv (σOf (an b z) Sy) 24).eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * i)) (ha : g 23 ≠ 0)
    (hb : b = true ↔ pre ≠ []) (hz : z = true ↔ i = 0) :
    AtQ 8 F k S σ xs m0 (an b z) (PPv rt S L σ xs m0 b z) (gOf (σOf (an b z) Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf (an b z) Sy) (A.envAt k g st.data) with hg'
  have G : PivG g g' L := pivG_of hA hA1 hAl (B := an b z) cut_rs1 (by cases b <;> cases z <;> rfl) hok hσ hL hz0
  have hlen : pre.length + cur.length = xs.length := by simpa using hloop.2.1.length_eq
  have e24 : g' 24 = BitVec.ofNat 64 (8 * i) := h24
  have e20 : g' 20 = off (reg m0 .rdi) (8 * pre.length) := G.e20.trans hloop.2.2.2.1
  have e2924 : z = false → g' 29 = g' 20 + g' 24 := fun hzf => QsL.al29_eq h29 (by rw [hzf]; cases b <;> rfl) _
  have e29 : z = false → g' 29 = off (reg m0 .rdi) (8 * (pre.length + i)) := fun hzf => by
    rw [e2924 hzf, e20, e24, off, off, addr_add, Nat.mul_add]
  obtain ⟨e23, hko, hbp⟩ := anc_of hloop.2.2.2.2.2 ha hlen hb (xs := xs)
  have hok' : ∀ κ ∈ [RK.got] ++ pivK pre.length i z ++ [ancK pre.length b], κ.Ok xs m0 := fun κ hκ => by
    simp only [List.mem_append, List.mem_singleton] at hκ
    rcases hκ with (rfl | hκ) | rfl
    · trivial
    · cases z <;> simp [pivK] at hκ <;> rcases hκ with rfl | rfl <;> exact ⟨by decide, by omega⟩
    · exact hko
  have hborn : ∀ r (κ : RK), ([RK.got] ++ pivK pre.length i z ++ [ancK pre.length b])[r]? = some κ →
      (r + 1 ∈ (an b z).born ↔ κ.born = true) := fun r κ h => by
    rw [an_born]
    cases b <;> cases z <;> rcases r with _ | _ | _ | _ | r <;> simp [pivK, ancK] at h <;> subst h <;>
      simp [RK.born]
  obtain ⟨hreg, hap⟩ := regs_ok hpre (an_regions G.e18 e20 e29 (G.e23.trans e23)) hok' hborn (piv_dis hz hbp)
  suffices h : AtQ 8 F k S σ xs m0 (an b z)
      (Piv UsizeAt 8 Le rt S L σ xs m0 fun pre _ i => g' 23 ≠ 0 ∧ (b = true ↔ pre ≠ []) ∧ (z = true ↔ i = 0))
        g' st' from
    AtQ.withP h h.p
  refine to_piv hpre hS hA hA0 hAd hm hpc hok hl hdf hrt hloop h33 G.e17 G.e20 G.e21 G.e23 G.lim hi e24
    ⟨by rw [G.e23]; exact ha, hb, hz⟩ cut_rs0 rfl hreg hap ?_ (by cases b <;> cases z <;> rfl)
  intro q hq
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have hb' : ∀ r b0 n, ((an b z).regions g')[r]? = some (b0, n) → ((an b z).envAt k g' st'.data).base r = b0 :=
    fun r b0 n h => Env.base_eq h
  rw [an_aliases] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> rw [z0, BitVec.add_zero]
  · show g' 20 = _
    exact (hb' 2 _ 8 (by cases b <;> cases z <;> rfl)).symm
  · rw [pvA, add64, ev_add]
    show g' 20 + g' 24 = _
    cases z
    · show _ = ((an b false).envAt k g' st'.data).base 3
      rw [hb' 3 _ 8 (by cases b <;> rfl)]; exact (e2924 rfl).symm
    · show _ = ((an b true).envAt k g' st'.data).base 2
      rw [hb' 2 _ 8 (by cases b <;> rfl), e24, hz.mp rfl]; exact BitVec.add_zero _
  · show g' 23 = _
    cases z
    · exact (hb' 4 _ 8 (by cases b <;> rfl)).symm
    · exact (hb' 3 _ 8 (by cases b <;> rfl)).symm

/-- **A leaf into the pivot's swap without an ancestor pivot** `pz z`, the pivot `cur[i]`: `z` the pivot `v[0]`. -/
theorem into_pz (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ 8 F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hA1 : A.rs[1]? = some (18, 8)) (hAl : A.labels = labels0)
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {z : Bool}
    (hpc : st'.pc = Host.addrOf (k + (pz z).i)) {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 (σOf (pz z) Sy) A (pz z) 2 Sy lim = true) (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ F)
    {piv : Sym → Bool} (hσ : QsL.σPiv (σOf (pz z) Sy) piv = true)
    (h29 : QsL.al29 (pz z) (σOf (pz z) Sy) = true) (hdf : st.data.df = false) {σc : RtState}
    {pre cur : List Nat} (hrt : RtNow 8 rt S σ xs m0 σc st.data) (hloop : Loop UsizeAt 8 Le xs m0 g st.data pre cur)
    (h33 : 33 ≤ cur.length) (hL : Lim L g) (hz0 : 0 < (g 22).toNat) {i : Nat} (hi : i < cur.length)
    (h24 : (sv (σOf (pz z) Sy) 24).eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * i)) (ha : g 23 = 0)
    (hz : z = true ↔ i = 0) :
    AtQ 8 F k S σ xs m0 (pz z) (PPz rt S L σ xs m0 z) (gOf (σOf (pz z) Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf (pz z) Sy) (A.envAt k g st.data) with hg'
  have G : PivG g g' L := pivG_of hA hA1 hAl (B := pz z) cut_rs1 (by cases z <;> rfl) hok hσ hL hz0
  have hlen : pre.length + cur.length = xs.length := by simpa using hloop.2.1.length_eq
  have e24 : g' 24 = BitVec.ofNat 64 (8 * i) := h24
  have e20 : g' 20 = off (reg m0 .rdi) (8 * pre.length) := G.e20.trans hloop.2.2.2.1
  have e2924 : z = false → g' 29 = g' 20 + g' 24 := fun hzf => QsL.al29_eq h29 (by rw [hzf]; rfl) _
  have e29 : z = false → g' 29 = off (reg m0 .rdi) (8 * (pre.length + i)) := fun hzf => by
    rw [e2924 hzf, e20, e24, off, off, addr_add, Nat.mul_add]
  have hok' : ∀ κ ∈ [RK.got] ++ pivK pre.length i z, κ.Ok xs m0 := fun κ hκ => by
    cases z <;> simp [pivK] at hκ <;> rcases hκ with rfl | rfl | rfl <;>
      first | trivial | exact ⟨by decide, by omega⟩
  have hborn : ∀ r (κ : RK), ([RK.got] ++ pivK pre.length i z)[r]? = some κ →
      (r + 1 ∈ (pz z).born ↔ κ.born = true) := fun r κ h => by
    rw [pz_born]
    cases z <;> rcases r with _ | _ | _ | r <;> simp [pivK] at h <;> subst h <;> simp [RK.born]
  obtain ⟨hreg, hap⟩ := regs_ok hpre (pz_regions G.e18 e20 e29) hok' hborn (pz_dis hz)
  suffices h : AtQ 8 F k S σ xs m0 (pz z)
      (Piv UsizeAt 8 Le rt S L σ xs m0 fun _ _ i => g' 23 = 0 ∧ (z = true ↔ i = 0)) g' st' from AtQ.withP h h.p
  refine to_piv hpre hS hA hA0 hAd hm hpc hok hl hdf hrt hloop h33 G.e17 G.e20 G.e21 G.e23 G.lim hi e24
    ⟨by rw [G.e23]; exact ha, hz⟩ cut_rs0 rfl hreg hap ?_ (by cases z <;> rfl)
  intro q hq
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have hb' : ∀ r b0 n, ((pz z).regions g')[r]? = some (b0, n) → ((pz z).envAt k g' st'.data).base r = b0 :=
    fun r b0 n h => Env.base_eq h
  rw [pz_aliases] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rw [z0, BitVec.add_zero]
  · show g' 20 = _
    exact (hb' 2 _ 8 (by cases z <;> rfl)).symm
  · rw [pvA, add64, ev_add]
    show g' 20 + g' 24 = _
    cases z
    · show _ = ((pz false).envAt k g' st'.data).base 3
      rw [hb' 3 _ 8 rfl]; exact (e2924 rfl).symm
    · show _ = ((pz true).envAt k g' st'.data).base 2
      rw [hb' 2 _ 8 rfl, e24, hz.mp rfl]; exact BitVec.add_zero _

end

end

end ProverAsm.Bus.X64.Sort.QsU
