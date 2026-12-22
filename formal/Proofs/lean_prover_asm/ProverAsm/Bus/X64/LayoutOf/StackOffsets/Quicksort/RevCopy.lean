module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.EqEnd
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.WalksP4
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Fill

/-!
# `quicksort`'s first partition: the right part's reversed copy

After `memcpy` of the left part (`cp1`), the scratch's right part, stored reversed at its end, is
copied back into `v` after the left part in its order: by sixteen words (`w16`), then four (`w4`),
then one (`w1`). `PRW` is the copy after `cc` words, `cur`'s words then `rcopy q cur cc`; `PW16`,
`PW4`, `PW1` add the loops' registers. `cp1_step`: from `cp1` to the loop its length picks. The left
part is shorter than `cur` (the pivot is not less than itself), so the copy is never empty: the
edges past it are refuted.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

/-! ## The code's arithmetic -/

/-- Equal `BitVec.ofNat`s from equal remainders. -/
theorem ofNat_congr {x y : Nat} (h : x % 2 ^ 64 = y % 2 ^ 64) : BitVec.ofNat 64 x = BitVec.ofNat 64 y :=
  BitVec.eq_of_toNat_eq (by simpa only [BitVec.toNat_ofNat] using h)

/-- Two offsets added. -/
theorem lin (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem neg_ofNat {x : Nat} (h : x ≤ 2 ^ 64) : -BitVec.ofNat 64 x = BitVec.ofNat 64 (2 ^ 64 - x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

theorem sub_ofNat {x y : Nat} (hy : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `x` with its low `k` bits cleared, `k ≤ 4`. -/
theorem and_low {x : Nat} (hx : x < 2 ^ 64) {k : Nat} (hk : k ≤ 64) :
    BitVec.ofNat 64 x &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ k) = BitVec.ofNat 64 (2 ^ k * (x / 2 ^ k)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by have := Nat.two_pow_pos k; omega),
    StackOffsets.and_mask x 64 k hx hk, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_div_le x _) hx),
    Nat.mul_comm]

section
variable [Kraken.Labels] {E : Env}

theorem ev_sub (a b : Sym) : (Sym.bin .sub .W64 a b).eval E = a.eval E - b.eval E := by
  simp [Sym.eval, BinOp.apply, low, ext]

theorem ev_and (a b : Sym) : (Sym.bin .and .W64 a b).eval E = a.eval E &&& b.eval E := by
  simp [Sym.eval, BinOp.apply, low, ext]

theorem ev_neg (a : Sym) : (Sym.un .neg .W64 a).eval E = -a.eval E := by
  simp [Sym.eval, UnOp.apply, low, ext]

end

/-! ## The copy's facts -/

/-- `cur`'s words after the left part's copy to its start and `cc` words of the right part copied
after it. -/
abbrev rcopy (q : Nat → Bool) (cur : List Nat) (cc : Nat) : List Nat :=
  cur.filter q ++ (cur.filter fun x => !q x).take cc ++ cur.drop ((cur.filter q).length + cc)

theorem rcopy_zero (q : Nat → Bool) (cur : List Nat) : rcopy q cur 0 = lcopy q cur := by
  simp only [rcopy, lcopy, List.take_zero, List.append_nil, Nat.add_zero]

/-- **A partition's right part's copy after `cc` words**, with the side `q`: `PCPW` with `cur`'s
words `rcopy q cur cc`, the right part's length (ghost 66). -/
def PRW [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp cc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 e c g ∧ SubW m0 sizes xs A cur B (rcopy q cur cc) g d ∧ 33 ≤ cur.length ∧
    g 25 = BitVec.ofNat 64 ℓ ∧ ℓ < 2 ^ 32 ∧ ℓ ≤ L ∧ Anc m0 sizes cur g ∧ 1 ≤ ℓ ∧ Piv cur pp g ∧
    g 28 = BitVec.ofNat 64 (cur.getD pp 0) ∧ g 43 = sp ∧ g 44 = BitVec.ofNat 64 sizes.length ∧
    g 32 = BitVec.ofNat 64 (cur.filter q).length ∧ Parts m0 q cur.length cur d ∧
    g 66 = BitVec.ofNat 64 (cur.filter fun x => !q x).length ∧
    cc ≤ (cur.filter fun x => !q x).length

/-- **The copy by sixteen words** (`w16`) after `cc` words, a multiple of `16`, sixteen more left
before the last multiple of `16`: the scratch's end less `32` bytes (ghost 61), `-cc` (62), `v + 96`
past the copied words (63), the multiple of `16` and its negation (65, 64), the regions' bases (67,
68): the scratch's `16` words before the copied ones, `v`'s `16` words after them. -/
def PW16 [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp cc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PRW q L ℓ m0 sizes xs A cur B e c sp pp cc g d ∧
    g 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - 4)) ∧ g 62 = -BitVec.ofNat 64 cc ∧
    g 63 = g 22 + BitVec.ofNat 64 (8 * ((cur.filter q).length + cc + 12)) ∧
    g 65 = BitVec.ofNat 64 (16 * ((cur.filter fun x => !q x).length / 16)) ∧
    g 64 = -BitVec.ofNat 64 (16 * ((cur.filter fun x => !q x).length / 16)) ∧
    g 67 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - 16)) ∧
    g 68 = g 22 + BitVec.ofNat 64 (8 * ((cur.filter q).length + cc)) ∧
    cc % 16 = 0 ∧ cc + 16 ≤ 16 * ((cur.filter fun x => !q x).length / 16)

/-- **The copy by four words** (`w4`) after `cc` words, four more left before the last multiple of
`4`: the scratch's `4` words before the copied ones (ghosts 61, 67), `cc` (62), `v` past the left
part (63), the multiple of `4` (65), `v`'s `4` words after the copied ones (68). -/
def PW4 [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp cc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PRW q L ℓ m0 sizes xs A cur B e c sp pp cc g d ∧
    g 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - 4)) ∧ g 62 = BitVec.ofNat 64 cc ∧
    g 63 = g 22 + BitVec.ofNat 64 (8 * (cur.filter q).length) ∧
    g 65 = BitVec.ofNat 64 (4 * ((cur.filter fun x => !q x).length / 4)) ∧ g 67 = g 61 ∧
    g 68 = g 22 + BitVec.ofNat 64 (8 * ((cur.filter q).length + cc)) ∧
    cc % 4 = 0 ∧ cc + 4 ≤ 4 * ((cur.filter fun x => !q x).length / 4)

/-- **The copy by one word** (`w1`) after `cc` words, one more left: the scratch's word before the
copied ones (ghosts 61, 67), `v`'s index after them (62) and its word (68). -/
def PW1 [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp cc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PRW q L ℓ m0 sizes xs A cur B e c sp pp cc g d ∧
    g 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - 1)) ∧
    g 62 = BitVec.ofNat 64 ((cur.filter q).length + cc) ∧ g 67 = g 61 ∧
    g 68 = g 22 + BitVec.ofNat 64 (8 * ((cur.filter q).length + cc)) ∧
    cc + 1 ≤ (cur.filter fun x => !q x).length

/-- The first partition's left part is shorter than `cur`: the pivot is not less than itself. -/
theorem left_lt {sizes cur : List Nat} {pp : Nat} (h : pp < cur.length) :
    (cur.filter (qP sizes cur pp)).length < cur.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨_, getD_mem h, by
    show ¬ltP sizes (cur.getD pp 0) (cur.getD pp 0) = true
    rw [ltP_self]; decide⟩

theorem frameCut_w16 : FrameCut w16 := ⟨rfl, fun q hq => by simpa [w16, cpCut] using hq⟩
theorem frameCut_w4 : FrameCut w4 := ⟨rfl, fun q hq => by simpa [w4, cpCut] using hq⟩
theorem frameCut_w1 : FrameCut w1 := ⟨rfl, fun q hq => by simpa [w1, cpCut] using hq⟩

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-! ## The copies' regions -/

/-- **A copy's regions**: the scratch's `w` words from its word `j` (region 5, ghost 67) and `cur`'s
`w` words from its word `j'` (region 6, ghost 68). -/
theorem cp_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {w : Nat} (hw : 0 < w)
    (hrs : B.rs = rs0 ++ [(67, 8 * w), (68, 8 * w)]) (hb : B.born = [5, 6])
    (hro : 0 ∉ B.ro ∧ 1 ∈ B.ro ∧ 2 ∈ B.ro ∧ 3 ∈ B.ro ∧ 4 ∈ B.ro ∧ 5 ∉ B.ro ∧ 6 ∉ B.ro)
    {g : Nat → BitVec 64} {A cur B' : List Nat} (hperm : (A ++ cur ++ B').Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {j j' : Nat}
    (e67 : g 67 = reg m0 .rdx + BitVec.ofNat 64 (8 * j)) (e68 : g 68 = g 22 + BitVec.ofNat 64 (8 * j'))
    (hj : j + w ≤ cur.length) (hj' : j' + w ≤ cur.length) :
    RegsOk σ S m0 B g ∧ BornApart B g := by
  obtain ⟨-, -, -, -, -, -, hrcx, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B').length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hrcx' : cur.length ≤ (reg m0 .rcx).toNat := by omega
  have r5 : (B.regions g)[5]? = some (g 67, 8 * w) := by rw [Cut.regions_get, hrs]; rfl
  have r6 : (B.regions g)[6]? = some (g 68, 8 * w) := by rw [Cut.regions_get, hrs]; rfl
  refine regs_of hpre hclo e17 (by rw [hrs]; rfl) ⟨hro.1, hro.2.1, hro.2.2.1, hro.2.2.2.1, hro.2.2.2.2.1⟩
    (by rw [hb]; decide) (fun r hr b n hbr => ?_) (fun r r2 b b2 n n2 hlt hr hr2 hb' hb2 => ?_)
  · have hr' : r = 5 ∨ r = 6 := by
      by_contra h
      rw [Cut.regions_get, hrs, List.getElem?_eq_none (by simp [rs0]; omega)] at hbr
      cases hbr
    rcases hr' with rfl | rfl
    · rw [r5] at hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e67]
      exact s_born hpre hro.2.2.2.2.2.1 (by rw [hb]; simp) hw (by omega)
    · rw [r6] at hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e68, e22]
      exact cur_born hpre hperm hro.2.2.2.2.2.2 (by rw [hb]; simp) hw hj'
  · rw [hb] at hr hr2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    obtain ⟨rfl, rfl⟩ : r = 5 ∧ r2 = 6 := by omega
    rw [r5] at hb'
    rw [r6] at hb2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb').symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    rw [e67, e68, e22, cur_addr]
    exact Apart.symm' (vs_apart hpre (by omega) (by omega) hw hw)

/-! ## A leaf at the copies' cuts -/

/-- The copies' alias at a ghost's word: `v + 8 x` at region `r`'s offset `o`. -/
theorem al_eq {B' : Cut2} {g : Nat → BitVec 64} {d : MachineData} {s : Sym} {j r n : Nat} {o : Int}
    (h : B'.rs[r]? = some (j, n)) (hs : s.eval (B'.envAt k g d) = g j + BitVec.ofInt 64 o) :
    s.eval (B'.envAt k g d) = (B'.envAt k g d).base r + BitVec.ofInt 64 o := by
  rw [base_of h]
  exact hs

/-- **A leaf at `w16`**, its facts at the leaf's state. -/
theorem to_w16 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st)
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + w16.i)) {σ' : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ' A' w16 p Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {q : Nat → Bool} {ℓ pp cc : Nat} {A cur B : List Nat}
    (hP : PW16 q L ℓ m0 sizes xs A cur B e c sp pp cc (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) w16 (Pq rt σ S m0 w16 (PW16 q L ℓ m0 sizes xs A cur B e c sp pp cc))
      (gOf σ' (A'.envAt k g st.data)) st' := by
  have e17 := e17_edge hA hok
  set g' := gOf σ' (A'.envAt k g st.data) with hg'
  obtain ⟨⟨hclo, ⟨e22, -, -, hperm, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, hcr⟩, e61, e62, e63, -, -,
    e67, e68, -, hc16⟩ := _root_.id hP
  have hlr := List.length_eq_length_filter_add (l := cur) q
  have hrl : 16 * ((cur.filter fun x => !q x).length / 16) ≤ (cur.filter fun x => !q x).length :=
    Nat.mul_div_le _ _
  obtain ⟨hreg', hba'⟩ := cp_regs hpre (B := w16) (w := 16) (by decide) rfl rfl (by decide) hperm hclo e17 e22 e67 e68
    (by omega) (by omega)
  refine next_at hpre hS hA hcA frameCut_w16 (by decide) hm hpc hok hreg' hba' (fun a ha => ?_)
    (fun q hq => by cases hq) hP
  change a ∈ clos2 ++ _ at ha
  rcases List.mem_append.mp ha with ha | ha
  · exact clos2_al hpre (B := w16) rfl e17 hclo hk' a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  have hn : cur.length < 2 ^ 64 := by
    have := v_end hpre; have hlen := hperm.length_eq; simp only [List.length_append] at hlen; omega
  rcases ha with rfl | rfl
  · refine al_eq (j := 67) (n := 128) rfl ?_
    rw [ev_add, ev_mul8]
    show g' 61 + g' 62 * BitVec.ofNat 64 8 = g' 67 + BitVec.ofInt 64 96
    rw [e61, e62, e67, neg_ofNat (by omega), ofNat_mul8',
      show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl, lin, lin]
    congr 1
    exact ofNat_congr (by omega)
  · refine al_eq (j := 68) (n := 128) rfl ?_
    show g' 63 = g' 68 + BitVec.ofInt 64 96
    rw [e63, e68, show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl, lin, Nat.mul_add]

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
