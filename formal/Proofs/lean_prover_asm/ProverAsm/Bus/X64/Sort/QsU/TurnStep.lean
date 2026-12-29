module

public import ProverAsm.Bus.X64.Sort.QsU.Turn

/-!
# `quicksort<usize>`: a turn's step and the partition's loop

`to_turn`, `to_bk`: a leaf into a turn's cut or the pivot's swap back, its regions (the GOT slot kept, `got_keep`; the
gap and the count's element inside the slice). `turn_step`: from a turn's cut, the turn on its element to the next
turn's cut (the gap's address up by `8`) or, after the last turn, to the pivot's swap back with the partition done.
`part_loop`: the turns, by induction on the gap's address.
-/

namespace ProverAsm.Bus.X64.Sort.QsU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open QsL (σOf limOf substG substOk keeps condB)
open ProverX64V3Clmul.Std.UsizeLt4

set_option Elab.async false

@[expose] public section

theorem tc_regions (eq : Bool) (t : TK) (s : Bool) (g : Nat → BitVec 64) :
    (tc eq t s).regions g = [(g 17, F + 8), (g 18, 8), (g 31, tw t)] ++ (if s then [] else [(g 36, 8)]) := by
  cases eq <;> cases t <;> cases s <;> rfl

theorem bkc_regions (eq z : Bool) (g : Nat → BitVec 64) :
    (bkc eq z).regions g = [(g 17, F + 8), (g 18, 8), (g 20, 8)] ++ (if z then [] else [(g 40, 8)]) := by
  cases eq <;> cases z <;> rfl

theorem bkc_rs0 (eq z : Bool) : (bkc eq z).rs[0]? = some (17, F + 8) := by cases eq <;> cases z <;> rfl
theorem bkc_rs1 (eq z : Bool) : (bkc eq z).rs[1]? = some (18, 8) := by cases eq <;> cases z <;> rfl
theorem bkc_dirty (eq z : Bool) : (bkc eq z).dirty = frD := by cases eq <;> cases z <;> rfl
theorem bkc_labels (eq z : Bool) : (bkc eq z).labels = labels0 := by cases eq <;> cases z <;> rfl
theorem bkc_ro (eq z : Bool) : (bkc eq z).ro = [1] := by cases eq <;> cases z <;> rfl
theorem bkc_bounds (eq z : Bool) : (bkc eq z).bounds = [] := by cases eq <;> cases z <;> rfl
theorem bkc_born (eq z : Bool) : (bkc eq z).born = if z then [2] else [2, 3] := by cases eq <;> cases z <;> rfl
theorem bkc_aliases (eq z : Bool) :
    (bkc eq z).aliases = [(.var 20, 2, 0), (cntA, if z then 2 else 3, 0)] := by cases eq <;> cases z <;> rfl
theorem bkc_i (eq z : Bool) : (bkc eq z).i = (bkc eq true).i := by cases eq <;> rfl
theorem bkc_dirty' (eq z : Bool) : ∀ q ∈ (bkc eq z).dirty, q = (0, 0, F) := fun q hq => by
  rw [bkc_dirty] at hq; exact List.mem_singleton.mp hq

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **The GOT slot kept** across an edge into a cut with it as region 1. -/
theorem got_keep {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtQ 8 F k S σ xs m0 A P g st)
    (hA1 : A.rs[1]? = some (18, 8)) (hAl : A.labels = labels0) {σ' : List (Nat × Sym)} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ' A B p Sy lim = true) (hB1 : B.rs[1]? = some (18, 8))
    (hBl : B.labels = labels0) : gOf σ' (A.envAt k g st.data) 18 = gotAddr "memcpy" := by
  simp only [edgeOk2, Bool.and_eq_true] at hok
  have hlo := hok.2
  simp only [labelsOk, hBl, labels0, List.all_cons, List.all_nil, Bool.and_true] at hlo
  split at hlo
  · rename_i r' hr
    rw [hAl] at hlo
    simp only [labels0, List.lookup, beq_self_eq_true, beq_iff_eq, Option.some.injEq] at hlo
    subst hlo
    obtain ⟨b, nB, nA, hb, ha⟩ :=
      rmap_spec (fun _ _ => rfl : GOk σ' [] (A.envAt k g st.data) (gOf σ' (A.envAt k g st.data))) hr
    rw [Cut.regions_get, hB1] at hb
    rw [Cut.regions_get, hA1] at ha
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb ha
    rw [hb.1, ← ha.1]
    exact base_got hA hA1 hAl
  · cases hlo

/-- An address `8 m` into the slice. -/
theorem a8 (hpre : Pre rt S L σ xs m0) {m : Nat} (hm : m ≤ xs.length) :
    (reg m0 .rdi + BitVec.ofNat 64 (8 * m)).toNat = (reg m0 .rdi).toNat + 8 * m := by
  have := slice_end hpre.1.1; exact toNat_add_ofNat _ _ (by omega)

/-- **A leaf into a turn's cut** `tc eq t s`, its ghosts the turn's state with the gap `gi` and the count `kk`; the
count's element (ghost 36) unless at the gap. -/
theorem to_turn (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtQ 8 F k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, F + 8)) (hA1 : A.rs[1]? = some (18, 8))
    (hAl : A.labels = labels0) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {eq : Bool} {t : TK} {s : Bool}
    (hpc : st'.pc = Host.addrOf (k + (tc eq t s).i)) {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ' A (tc eq t s) 2 Sy lim = true) (hl : LimOk 8 F xs m0 A g lim)
    {σc : RtState} {pre : List Nat} {p : Nat} {ys M : List Nat} {gi kk : Nat}
    (hT : TurnU rt S L σ xs m0 eq (gOf σ' (A.envAt k g st.data)) st'.data σc pre p ys M gi kk)
    (hroom : gi + (if t = .en then 1 else 2) ≤ ys.length) (hs : s = true ↔ kk = gi)
    (h36 : s = false → gOf σ' (A.envAt k g st.data) 36 =
      gOf σ' (A.envAt k g st.data) 20 + BitVec.ofNat 64 (8 * (kk + 1)))
    (h44 : t = .t1 ∨ t = .ta → gOf σ' (A.envAt k g st.data) 44 =
      gOf σ' (A.envAt k g st.data) 31 + BitVec.ofNat 64 8)
    (hQ : QK eq t (gOf σ' (A.envAt k g st.data)) gi ys.length) :
    AtQ 8 F k S σ xs m0 (tc eq t s) (PT rt S L σ xs m0 eq t s) (gOf σ' (A.envAt k g st.data)) st' := by
  set E0 := A.envAt k g st.data with hE0
  set g' := gOf σ' E0 with hg'
  set B := tc eq t s with hB
  have hP := hT.part
  have hcy := hT.cyc
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen := part_len hP
  have hgi : gi < ys.length := hcy.hg
  have hkg : kk ≤ gi := hcy.hk
  have h17 : g' 17 = g 17 := by show (sv _ 17).eval E0 = _; rw [QsL.sv_low2 hok (by decide)]; rfl
  have h18 : g' 18 = gotAddr "memcpy" := got_keep hA hA1 hAl hok (tc_rs1 eq t s) (tc_labels eq t s)
  have hrs := tc_regions eq t s g'
  have e20 : g' 20 = off (reg m0 .rdi) (8 * pre.length) := hP.v
  set c := if t = .en then 1 else 2 with hc
  have tw' : tw t = 8 * c := by rw [hc]; unfold tw; split <;> rfl
  have hc1 : 1 ≤ c := by rw [hc]; split <;> omega
  have s31 : InSl 8 xs m0 (g' 31) (tw t) :=
    ⟨8 * pre.length + 8 * (gi + 1), by rw [tw']; omega, by rw [hT.gap, e20, off, addr_add]⟩
  have s36 : InSl 8 xs m0 (g' 20 + BitVec.ofNat 64 (8 * (kk + 1))) 8 :=
    ⟨8 * pre.length + 8 * (kk + 1), by omega, by rw [e20, off, addr_add]⟩
  have hreg : ∀ j, 1 ≤ j → ∀ b n, (B.regions g')[j]? = some (b, n) →
      (j = 1 ∧ b = g' 18 ∧ n = 8) ∨ (j = 2 ∧ b = g' 31 ∧ n = tw t) ∨ (j = 3 ∧ s = false ∧ b = g' 36 ∧ n = 8) :=
    fun j hj b n hb => by
      rw [hrs] at hb
      cases s
      · match j, hj, hb with
        | 1, _, hb => simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
        | 2, _, hb => simp at hb; exact .inr (.inl ⟨rfl, hb.1.symm, hb.2.symm⟩)
        | 3, _, hb => simp at hb; exact .inr (.inr ⟨rfl, rfl, hb.1.symm, hb.2.symm⟩)
        | j + 4, _, hb => simp at hb
      · match j, hj, hb with
        | 1, _, hb => simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
        | 2, _, hb => simp at hb; exact .inr (.inl ⟨rfl, hb.1.symm, hb.2.symm⟩)
        | j + 3, _, hb => simp at hb
  have hborn : ∀ j, (j = 2 ∨ (j = 3 ∧ s = false)) → j ∈ B.born := fun j hj => by
    rw [tc_born]
    rcases hj with rfl | ⟨rfl, rfl⟩
    · cases s <;> simp [turnBorn]
    · simp [turnBorn]
  have hk'g : s = false → kk < gi := fun h2 => by
    have : kk ≠ gi := fun e => by rw [← hs] at e; rw [e] at h2; cases h2
    omega
  have t31 : (g' 31).toNat = (reg m0 .rdi).toNat + 8 * pre.length + 8 * (gi + 1) := by
    rw [hT.gap, e20, off, addr_add, toNat_add_ofNat _ _ (by omega)]; omega
  have t36 : s = false → (g' 36).toNat = (reg m0 .rdi).toNat + 8 * pre.length + 8 * (kk + 1) :=
    fun h2 => by rw [h36 h2, e20, off, addr_add, toNat_add_ofNat _ _ (by omega)]; omega
  have gap31 : ∀ {b n}, InSl 8 xs m0 b n → 0 < n → Apart (gotAddr "memcpy") 8 b n := fun h hn => got_apart_sl hpre hn h
  have sym : ∀ {a n b m}, Apart a n b m → Apart b m a n := fun h => Or.symm h
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl (tc_rs0 eq t s) (tc_dirty eq t s) h17
    (fun j hj b n hb => ?_) (fun j j2 b n b2 n2 hj hj2 hne hb hb2 _ => ?_) (fun q hq => ?_)
    (fun q hq => by rw [tc_bounds] at hq; cases hq) ⟨σc, pre, p, ys, M, gi, kk, hT, hs, h36, hQ⟩
  · rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩
    · rw [h18]; exact got_regOk hpre (by rw [tc_born]; cases s <;> simp [turnBorn])
    · exact regOk_of_sl hpre s31 (by rw [tw']; omega) (hborn 2 (.inl rfl))
    · rw [h36 h2]; exact regOk_of_sl hpre s36 (by omega) (hborn 3 (.inr ⟨rfl, h2⟩))
  · rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩ <;>
      rcases hreg j2 hj2 b2 n2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2', rfl, rfl⟩
    · exact absurd rfl hne
    · rw [h18]; exact gap31 s31 (by rw [tw']; omega)
    · rw [h18, h36 h2']; exact gap31 s36 (by omega)
    · rw [h18]; exact sym (gap31 s31 (by rw [tw']; omega))
    · exact absurd rfl hne
    · have := hk'g h2'; unfold Apart; rw [t31, t36 h2', tw']; omega
    · rw [h18, h36 h2]; exact sym (gap31 s36 (by omega))
    · have := hk'g h2; unfold Apart; rw [t31, t36 h2, tw']; omega
    · exact absurd rfl hne
  · have hb : ∀ j b n, (B.regions g')[j]? = some (b, n) → (B.envAt k g' st'.data).base j = b :=
      fun j b n h => Env.base_eq h
    have b2 : (B.envAt k g' st'.data).base 2 = g' 31 := hb 2 _ _ (by rw [hrs]; rfl)
    have z : BitVec.ofInt 64 0 = 0#64 := rfl
    have z8 : BitVec.ofInt 64 8 = BitVec.ofNat 64 8 := rfl
    rw [tc_aliases] at hq
    have hk60 : kk < 2 ^ 60 := by omega
    simp only [List.mem_append] at hq
    rcases hq with hq | hq
    · cases t <;> simp only [tAl, List.mem_cons, List.not_mem_nil, or_false] at hq
      · subst hq; show g' 44 = _; rw [b2, z8]; exact h44 (.inl rfl)
      · subst hq; show g' 31 = _; rw [b2, z, BitVec.add_zero]
      · rcases hq with rfl | rfl
        · show g' 31 = _; rw [b2, z, BitVec.add_zero]
        · show g' 44 = _; rw [b2, z8]; exact h44 (.inr rfl)
      · subst hq; show g' 31 = _; rw [b2, z, BitVec.add_zero]
    · simp only [turnAl, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      show (add64 (.var 34) (.bin .mul .W64 (.var 30) (.lit 8))).eval _ = _
      rw [add64, ev_add, ev_idx8 (E := B.envAt k g' st'.data) (a := .var 30) hT.cnt, z, BitVec.add_zero]
      show g' 34 + _ = _
      rw [hT.base, BitVec.add_assoc, ← BitVec.ofNat_add]
      cases hsm : s <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [hb 3 _ _ (by rw [hrs, hsm]; rfl), h36 hsm]; congr 2; ring
      · have := hs.mp hsm
        subst this
        rw [b2, hT.gap]; congr 2; ring

/-- **A leaf into the pivot's swap back** `bkc eq z`, the partition done (`PBk`); the count's element (ghost 40)
unless the count is `0`. -/
theorem to_bk (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtQ 8 F k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, F + 8)) (hA1 : A.rs[1]? = some (18, 8))
    (hAl : A.labels = labels0) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {eq z : Bool}
    (hpc : st'.pc = Host.addrOf (k + (bkc eq z).i)) {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ' A (bkc eq z) 2 Sy lim = true) (hl : LimOk 8 F xs m0 A g lim)
    (hP : PBk rt S L σ xs m0 eq z (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtQ 8 F k S σ xs m0 (bkc eq z) (PBk rt S L σ xs m0 eq z) (gOf σ' (A.envAt k g st.data)) st' := by
  set E0 := A.envAt k g st.data with hE0
  set g' := gOf σ' E0 with hg'
  set B := bkc eq z with hB
  obtain ⟨σc, pre, p, ys, M, kk, hPt, hperm, -, hkM, hz, h30, h40⟩ := id hP
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen := part_len hPt
  have hML : M.length = ys.length := hperm.length_eq
  have h17 : g' 17 = g 17 := by show (sv _ 17).eval E0 = _; rw [QsL.sv_low2 hok (by decide)]; rfl
  have h18 : g' 18 = gotAddr "memcpy" := got_keep hA hA1 hAl hok (bkc_rs1 eq z) (bkc_labels eq z)
  have hrs := bkc_regions eq z g'
  have e20 : g' 20 = off (reg m0 .rdi) (8 * pre.length) := hPt.v
  have s20 : InSl 8 xs m0 (g' 20) 8 := ⟨8 * pre.length, by omega, by rw [e20]⟩
  have s40 : InSl 8 xs m0 (g' 20 + BitVec.ofNat 64 (8 * kk)) 8 :=
    ⟨8 * pre.length + 8 * kk, by omega, by rw [e20, off, addr_add]⟩
  have hreg : ∀ j, 1 ≤ j → ∀ b n, (B.regions g')[j]? = some (b, n) →
      (j = 1 ∧ b = g' 18 ∧ n = 8) ∨ (j = 2 ∧ b = g' 20 ∧ n = 8) ∨ (j = 3 ∧ z = false ∧ b = g' 40 ∧ n = 8) :=
    fun j hj b n hb => by
      rw [hrs] at hb
      cases z
      · match j, hj, hb with
        | 1, _, hb => simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
        | 2, _, hb => simp at hb; exact .inr (.inl ⟨rfl, hb.1.symm, hb.2.symm⟩)
        | 3, _, hb => simp at hb; exact .inr (.inr ⟨rfl, rfl, hb.1.symm, hb.2.symm⟩)
        | j + 4, _, hb => simp at hb
      · match j, hj, hb with
        | 1, _, hb => simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
        | 2, _, hb => simp at hb; exact .inr (.inl ⟨rfl, hb.1.symm, hb.2.symm⟩)
        | j + 3, _, hb => simp at hb
  have hk0 : z = false → 1 ≤ kk := fun h => by
    rcases Nat.eq_zero_or_pos kk with h0 | h0
    · rw [← hz] at h0; rw [h0] at h; cases h
    · exact h0
  have t20 : (g' 20).toNat = (reg m0 .rdi).toNat + 8 * pre.length := by
    rw [e20, off, toNat_add_ofNat _ _ (by omega)]
  have t40 : z = false → (g' 40).toNat = (reg m0 .rdi).toNat + 8 * pre.length + 8 * kk := fun h2 => by
    rw [h40 h2, e20, off, addr_add, toNat_add_ofNat _ _ (by omega)]; omega
  have sym : ∀ {a n b m}, Apart a n b m → Apart b m a n := fun h => Or.symm h
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl (bkc_rs0 eq z) (bkc_dirty eq z) h17
    (fun j hj b n hb => ?_) (fun j j2 b n b2 n2 hj hj2 hne hb hb2 _ => ?_) (fun q hq => ?_)
    (fun q hq => by rw [bkc_bounds] at hq; cases hq) hP
  · rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩
    · rw [h18]; exact got_regOk hpre (by rw [bkc_born]; cases z <;> simp)
    · exact regOk_of_sl hpre s20 (by omega) (by rw [bkc_born]; cases z <;> simp)
    · rw [h40 h2]; exact regOk_of_sl hpre s40 (by omega) (by rw [bkc_born, h2]; simp)
  · rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩ <;>
      rcases hreg j2 hj2 b2 n2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2', rfl, rfl⟩
    · exact absurd rfl hne
    · rw [h18]; exact got_apart_sl hpre (by omega) s20
    · rw [h18, h40 h2']; exact got_apart_sl hpre (by omega) s40
    · rw [h18]; exact sym (got_apart_sl hpre (by omega) s20)
    · exact absurd rfl hne
    · have := hk0 h2'; unfold Apart; rw [t20, t40 h2']; omega
    · rw [h18, h40 h2]; exact sym (got_apart_sl hpre (by omega) s40)
    · have := hk0 h2; unfold Apart; rw [t20, t40 h2]; omega
    · exact absurd rfl hne
  · have hb : ∀ j b n, (B.regions g')[j]? = some (b, n) → (B.envAt k g' st'.data).base j = b :=
      fun j b n h => Env.base_eq h
    have b2 : (B.envAt k g' st'.data).base 2 = g' 20 := hb 2 _ _ (by rw [hrs]; rfl)
    have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
    rw [bkc_aliases] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show g' 20 = _; rw [b2, z0, BitVec.add_zero]
    · show (add64 (.var 20) (.bin .mul .W64 (.var 30) (.lit 8))).eval _ = _
      rw [add64, ev_add, ev_idx8 (E := B.envAt k g' st'.data) (a := .var 30) h30, z0, BitVec.add_zero]
      cases hzz : z <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ((hb 3 _ _ (by rw [hrs, hzz]; rfl)).trans (h40 hzz)).symm
      · have : kk = 0 := hz.mp hzz
        subst this
        show g' 20 + _ = _
        rw [b2]; exact BitVec.add_zero _

end

/-! ## A turn's step -/

section

theorem off8 (v : BitVec 64) (a c : Nat) :
    BitVec.ofNat 64 c + (v + BitVec.ofNat 64 a) = v + BitVec.ofNat 64 (a + c) := by
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem offm8 (v : BitVec 64) (a : Nat) :
    v + BitVec.ofNat 64 (a + 8) + BitVec.ofNat 64 (2 ^ 64 - 8) = v + BitVec.ofNat 64 a := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (v + _), BitVec.add_comm (BitVec.ofNat 64 8),
    QsL.neg_sz (by decide), BitVec.add_zero]

theorem off_ult {v : BitVec 64} {a b : Nat} (ha : v.toNat + a < 2 ^ 64) (hb : v.toNat + b < 2 ^ 64) :
    (v + BitVec.ofNat 64 a).ult (v + BitVec.ofNat 64 b) = decide (a < b) := by
  show decide ((v + BitVec.ofNat 64 a).toNat < (v + BitVec.ofNat 64 b).toNat) = _
  rw [toNat_add_ofNat _ _ ha, toNat_add_ofNat _ _ hb]
  exact decide_eq_decide.mpr (by omega)

theorem off_beq {v : BitVec 64} {a b : Nat} (ha : v.toNat + a < 2 ^ 64) (hb : v.toNat + b < 2 ^ 64) :
    (v + BitVec.ofNat 64 a = v + BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat _ _ ha, toNat_add_ofNat _ _ hb] at this
    omega
  · rintro rfl; rfl

end

/-- Where a turn's step goes: a later turn's cut (the gap further), or the pivot's swap back. -/
def TNext [Host] (k S L : Nat) (rt : Runtime) (σ : RtState) (xs : List Nat) (m0 : MachineData) (eq : Bool)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  (∃ t' s' g', AtQ 8 F k S σ xs m0 (tc eq t' s') (PT rt S L σ xs m0 eq t' s') g' st ∧ g' 21 = g 21 ∧
    (g 31).toNat < (g' 31).toNat) ∨
  ∃ z g', AtQ 8 F k S σ xs m0 (bkc eq z) (PBk rt S L σ xs m0 eq z) g' st ∧ g' 21 = g 21

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
theorem keeps_g [Kraken.Labels] {σ' : List (Nat × Sym)} {js : List Nat} (h : keeps σ' js = true) {E : Env} {j : Nat}
    (hj : j ∈ js) : gOf σ' E j = E.vars j := QsL.keeps_eq h hj

/-- **A turn's step**: from a turn's cut, the turn on its element to a later turn's cut or, after the last, to the
pivot's swap back with the partition done. -/
theorem turn_step (hp : Placed code k) (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {eq : Bool} {t : TK} {s : Bool}
    (hA : AtQ 8 F k S σ xs m0 (tc eq t s) (PT rt S L σ xs m0 eq t s) g st) :
    Eventually (step1 Host.exe) (TNext k S L rt σ xs m0 eq g) st := by
  obtain ⟨σc, pre, p, ys, M, gi, kk, hT, hs, h36, hQ⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := wT eq t s
  have hP := hT.part
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen := part_len hP
  have hgi : gi < ys.length := hT.cyc.hg
  have hkg : kk ≤ gi := hT.cyc.hk
  set A := tc eq t s with hAdef
  set E0 := A.envAt k g st.data with hE0
  set n := ys.length with hn
  have v0 : (g 20).toNat = (reg m0 .rdi).toNat + 8 * pre.length := by
    rw [hP.v, off, toNat_add_ofNat _ _ (by omega)]
  have hv : ∀ a, a ≤ 8 * (n + 1) → (g 20).toNat + a < 2 ^ 64 := fun a ha => by omega
  have g31 : g 31 = g 20 + BitVec.ofNat 64 (8 * (gi + 1)) := hT.gap
  have e21 : E0.vars 21 = BitVec.ofNat 64 (n + 1) := hP.n
  have hend21 : (Sym.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 21) (.lit 8))).eval E0 =
      g 20 + BitVec.ofNat 64 (8 * (n + 1)) := by
    rw [ev_add, ev_idx8 (E := E0) (a := .var 21) e21]; rfl
  have hroom : gi + (if t = .en then 1 else 2) ≤ n := by
    cases t with
    | t1 => rw [ite_f (by decide)]; have := hQ.1; omega
    | t2 => rw [ite_f (by decide)]; cases eq <;> (have := hQ.1; omega)
    | ta => rw [ite_f (by decide)]; have := hQ.1; omega
    | en => rw [ite_t rfl]; have : gi + 1 = n := hQ; omega
  have h47 : eq = false → t = .t2 → g 30 = g 46 + g 47 := fun he ht => by
    subst he ht; exact hQ.2.2
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold tOk at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold tOk at h
  cases hst : lf.stop with
  | «at» i =>
    rw [hst] at h hpc
    dsimp only at h
    -- into the next turn `t'`, the gap one further
    have go : ∀ t' : TK, i = (tc eq t' true).i → t ≠ .en → gi + 1 + (if t' = .en then 1 else 2) ≤ n →
        (∀ s', tLeaf eq t s (tc eq t' s') lf.S = true ∧ tNx eq t t' (σOf (tc eq t' s') lf.S) = true) →
        (∀ s', gOf (σOf (tc eq t' s') lf.S) E0 31 = g 31 + BitVec.ofNat 64 8) →
        (∀ s', t' = .t1 ∨ t' = .ta → gOf (σOf (tc eq t' s') lf.S) E0 44 = gOf (σOf (tc eq t' s') lf.S) E0 31 +
          BitVec.ofNat 64 8) →
        (∀ s', QK eq t' (gOf (σOf (tc eq t' s') lf.S) E0) (gi + 1) n) →
        TNext k S L rt σ xs m0 eq g st' := by
      intro t' hi hen hroom' hsm h31 h44 hQ'
      have hr : gi + 1 < n := by split at hroom' <;> omega
      set x := xOf t ys M gi with hx
      set kk' := kk + if qOf eq p x then 1 else 0 with hkk'
      obtain ⟨he, hnx⟩ := hsm (decide (kk' = gi + 1))
      obtain ⟨hPt, g30, hkp, h36n, -⟩ := turn_leaf hpre hS hA hT hroom hs h36 h47 hm he
      set B := tc eq t' (decide (kk' = gi + 1)) with hB
      set g' := gOf (σOf B lf.S) E0 with hg'
      have hok := (tLeaf_parts he).1
      have hk3 : ∀ j ∈ [33, 34, 37], g' j = g j := fun j hj => by
        simp only [tNx, Bool.and_eq_true] at hnx
        exact keeps_g hnx.1 hj
      have hx' : x = M.getD (gi + 1) default := by rw [hx, xOf, ite_f hen]; rfl
      have hcyc := cyc_step hT.cyc hr
      rw [← hx'] at hcyc
      have hTn : TurnU rt S L σ xs m0 eq g' st'.data σc pre p ys (cyc M kk gi x) (gi + 1) kk' :=
        ⟨hPt, hcyc, by rw [hk3 33 (by simp)]; exact hT.piv, by rw [hk3 37 (by simp)]; exact hT.tmp, hT.tmpLt,
          by rw [hk3 34 (by simp), hkp 20 (by simp)]; exact hT.base,
          by rw [show g' 31 = g 31 + BitVec.ofNat 64 8 from h31 _, hkp 20 (by simp), g31, BitVec.add_assoc,
            ← BitVec.ofNat_add]; rfl, g30⟩
      have hAt := to_turn hpre hS hA (tc_rs0 eq t s) (tc_rs1 eq t s) (tc_labels eq t s) (tc_dirty' eq t s) hm
        (by rw [hpc, hi, tc_i eq t' (decide _)]) hok (turn_lim hT hroom h36) hTn hroom' (by simp)
        (fun hsf => h36n (by rw [tc_rs, hsf]; simp)) (h44 _) (hQ' _)
      refine .inl ⟨t', _, g', hAt, hkp 21 (by simp), ?_⟩
      rw [show g' 31 = g 31 + BitVec.ofNat 64 8 from h31 _, g31, BitVec.add_assoc, ← BitVec.ofNat_add,
        toNat_add_ofNat _ _ (hv _ (by omega)),
        toNat_add_ofNat _ _ (hv _ (by omega))]
      omega
    have gh : ∀ t', (i == (tc eq t' true).i) = true ∧ ([true, false].all fun s' =>
        tLeaf eq t s (tc eq t' s') lf.S && tNx eq t t' (σOf (tc eq t' s') lf.S)) = true →
        i = (tc eq t' true).i ∧ ∀ s', tLeaf eq t s (tc eq t' s') lf.S = true ∧
          tNx eq t t' (σOf (tc eq t' s') lf.S) = true := fun t' h => by
      simp only [beq_iff_eq, List.all_eq_true, Bool.and_eq_true] at h
      exact ⟨h.1, fun s' => h.2 s' (by cases s' <;> simp)⟩
    have cnd : ∀ {c : SBool} {b : Bool}, condB c b lf = true → c.eval E0 = b := fun h => QsL.condB_eval hc h
    -- a ghost the next turn's cut keeps
    have kp : ∀ t' s', tLeaf eq t s (tc eq t' s') lf.S = true → ∀ j ∈ [20, 21, 22, 23],
        gOf (σOf (tc eq t' s') lf.S) E0 j = g j := fun _ _ he _ hj => keeps_g (tLeaf_parts he).2.1 hj
    have v31 : (Sym.var 31).eval E0 = g 31 := rfl
    have v20 : (Sym.var 20).eval E0 = g 20 := rfl
    have a16 : BitVec.ofNat 64 16 + g 31 = g 20 + BitVec.ofNat 64 (8 * (gi + 1) + 16) := by rw [g31, off8]
    cases t with
    | t1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hi, hsm⟩ := gh .t2 h
      have hQ1 : Q1 g gi n := hQ
      refine .done _ <| go .t2 hi (by decide) (by rw [ite_f (by decide)]; have := hQ1.1; omega) hsm (fun s' => ?_)
        (fun s' h => by rcases h with h | h <;> cases h) (fun s' => ?_)
      · have hnx := (hsm s').2
        simp only [tNx, tMv, Bool.and_eq_true, beq_iff_eq] at hnx
        show (sv _ 31).eval E0 = _
        rw [hnx.2.1.2]; exact hQ1.2.2
      · obtain ⟨he, hnx⟩ := hsm s'
        simp only [tNx, tMv, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hnx
        have e35 : End35 (gOf (σOf (tc eq .t2 s') lf.S) E0) n := by
          unfold End35
          rw [keeps_g hnx.2.1.1 (List.mem_singleton_self _), kp _ _ he 20 (by simp)]; exact hQ1.2.1
        cases eq
        · refine ⟨by have := hQ1.1; omega, e35, ?_⟩
          obtain ⟨h46, h30⟩ := hnx.2.2.resolve_left (by decide)
          show (sv _ 30).eval E0 = (sv _ 46).eval E0 + (sv _ 47).eval E0
          rw [h30, ev_add]
        · exact ⟨by have := hQ1.1; omega, e35⟩
    | t2 =>
      obtain ⟨hlt, e35⟩ : gi + 1 < n ∧ End35 g n := by
        cases eq
        · have h2 : Q2L g gi n := hQ; exact ⟨h2.1, h2.2.1⟩
        · have h2 : Q2E g gi n := hQ; exact h2
      have c35v : c35.eval E0 = decide (gi + 3 < n) := by
        rw [c35, ev_ult, ev_add, ev_lit, v31, show (Sym.var 35).eval E0 = g 35 from rfl, a16, e35,
          toNat_add_ofNat _ _ (hv _ (by omega)), toNat_add_ofNat _ _ (hv _ (by omega))]
        exact decide_eq_decide.mpr (by omega)
      have cEv : cEnd.eval E0 = decide (gi + 2 = n) := by
        rw [cEnd, ev_eq, ev_add, ev_lit, v31, hend21, a16]
        exact decide_eq_decide.mpr ((off_beq (hv _ (by omega)) (hv _ (by omega))).trans (by omega))
      -- the gap and the next element moved on
      have m31 : ∀ {t' s'}, sv (σOf (tc eq t' s') lf.S) 31 =
          .bin .add .W64 (.bin .add .W64 (.lit 16) (.var 31)) (.lit m8) →
          gOf (σOf (tc eq t' s') lf.S) E0 31 = g 31 + BitVec.ofNat 64 8 := fun h31 => by
        show (sv _ 31).eval E0 = _
        rw [h31, ev_add, ev_add, ev_lit, ev_lit, v31, a16, m8, show 8 * (gi + 1) + 16 = 8 * (gi + 1) + 8 + 8 by
          omega, offm8, g31, BitVec.add_assoc, ← BitVec.ofNat_add]
      have m44 : ∀ {t' s'}, sv (σOf (tc eq t' s') lf.S) 44 = .bin .add .W64 (.lit 16) (.var 31) →
          sv (σOf (tc eq t' s') lf.S) 31 = .bin .add .W64 (sv (σOf (tc eq t' s') lf.S) 44) (.lit m8) →
          gOf (σOf (tc eq t' s') lf.S) E0 31 = g 31 + BitVec.ofNat 64 8 ∧
            gOf (σOf (tc eq t' s') lf.S) E0 44 = gOf (σOf (tc eq t' s') lf.S) E0 31 + BitVec.ofNat 64 8 := by
        intro t' s' h44 h31
        have e44 : gOf (σOf (tc eq t' s') lf.S) E0 44 = g 20 + BitVec.ofNat 64 (8 * (gi + 1) + 16) := by
          show (sv _ 44).eval E0 = _; rw [h44, ev_add, ev_lit, v31, a16]
        have e31 : gOf (σOf (tc eq t' s') lf.S) E0 31 = g 31 + BitVec.ofNat 64 8 := by
          show (sv _ 31).eval E0 = _
          rw [h31, ev_add, ev_lit]
          show gOf _ E0 44 + _ = _
          rw [e44, m8, show 8 * (gi + 1) + 16 = 8 * (gi + 1) + 8 + 8 by omega, offm8, g31, BitVec.add_assoc,
            ← BitVec.ofNat_add]
        refine ⟨e31, ?_⟩
        rw [e31, e44, g31, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (⟨hc35, hgo⟩ | ⟨⟨hc35, hce⟩, hgo⟩) | ⟨⟨hc35, hce⟩, hgo⟩
      · -- the next pair
        have h3 : gi + 3 < n := by have := cnd hc35; rw [c35v] at this; simpa using this
        obtain ⟨hi, hsm⟩ := gh .t1 hgo
        have hmv : ∀ s', gOf (σOf (tc eq .t1 s') lf.S) E0 31 = g 31 + BitVec.ofNat 64 8 ∧
            gOf (σOf (tc eq .t1 s') lf.S) E0 44 = gOf (σOf (tc eq .t1 s') lf.S) E0 31 + BitVec.ofNat 64 8 ∧
            gOf (σOf (tc eq .t1 s') lf.S) E0 35 = g 35 := fun s' => by
          have hnx := (hsm s').2
          simp only [tNx, tMv, Bool.and_eq_true, beq_iff_eq] at hnx
          exact ⟨(m44 hnx.2.1.2 hnx.2.2).1, (m44 hnx.2.1.2 hnx.2.2).2,
            keeps_g hnx.2.1.1 (List.mem_singleton_self _)⟩
        refine .done _ <| go .t1 hi (by decide) (by rw [ite_f (by decide)]; omega) hsm (fun s' => (hmv s').1)
          (fun s' _ => (hmv s').2.1) (fun s' => ⟨by omega, ?_, (hmv s').2.1⟩)
        unfold End35
        rw [(hmv s').2.2, kp _ _ (hsm s').1 20 (by simp)]; exact e35
      · -- the odd element
        have h3 : ¬gi + 3 < n := by have := cnd hc35; rw [c35v] at this; simpa using this
        have h2 : gi + 2 ≠ n := by have := cnd hce; rw [cEv] at this; simpa using this
        obtain ⟨hi, hsm⟩ := gh .ta hgo
        have hmv : ∀ s', gOf (σOf (tc eq .ta s') lf.S) E0 31 = g 31 + BitVec.ofNat 64 8 ∧
            gOf (σOf (tc eq .ta s') lf.S) E0 44 = gOf (σOf (tc eq .ta s') lf.S) E0 31 + BitVec.ofNat 64 8 ∧
            gOf (σOf (tc eq .ta s') lf.S) E0 32 = g 20 + BitVec.ofNat 64 (8 * (n + 1)) := fun s' => by
          have hnx := (hsm s').2
          simp only [tNx, tMv, Bool.and_eq_true, beq_iff_eq] at hnx
          exact ⟨(m44 hnx.2.1.1 hnx.2.1.2).1, (m44 hnx.2.1.1 hnx.2.1.2).2,
            by show (sv _ 32).eval E0 = _; rw [hnx.2.2]; exact hend21⟩
        refine .done _ <| go .ta hi (by decide) (by rw [ite_f (by decide)]; omega) hsm (fun s' => (hmv s').1)
          (fun s' _ => (hmv s').2.1) (fun s' => ⟨by omega, ?_, (hmv s').2.1⟩)
        rw [(hmv s').2.2, kp _ _ (hsm s').1 20 (by simp)]
      · -- the last turn
        have h2 : gi + 2 = n := by have := cnd hce; rw [cEv] at this; simpa using this
        obtain ⟨hi, hsm⟩ := gh .en hgo
        refine .done _ <| go .en hi (by decide) (by rw [ite_t rfl]; omega) hsm (fun s' => m31 ?_)
          (fun s' h => by rcases h with h | h <;> cases h) (fun s' => show gi + 1 + 1 = n by omega)
        have hnx := (hsm s').2
        simp only [tNx, tMv, Bool.and_eq_true, beq_iff_eq] at hnx
        exact hnx.2
    | ta =>
      have hQa : Qa g gi n := hQ
      have hgn := hQa.1
      have cTv : cTa.eval E0 = decide (gi + 2 = n) := by
        rw [cTa, ev_eq, ev_add, ev_lit, show (Sym.var 44).eval E0 = g 44 from rfl,
          show (Sym.var 32).eval E0 = g 32 from rfl, hQa.2.2, hQa.2.1, g31]
        rw [show g 20 + BitVec.ofNat 64 (8 * (gi + 1)) + 8 + BitVec.ofNat 64 8 =
          g 20 + BitVec.ofNat 64 (8 * (gi + 1) + 16) by
            rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add]; rfl]
        exact decide_eq_decide.mpr ((off_beq (hv _ (by omega)) (hv _ (by omega))).trans (by omega))
      have e44 : g 44 = g 31 + BitVec.ofNat 64 8 := hQa.2.2
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hct, hgo⟩ | ⟨hct, hgo⟩
      · have h2 : gi + 2 ≠ n := by have := cnd hct; rw [cTv] at this; simpa using this
        obtain ⟨hi, hsm⟩ := gh .ta hgo
        have hmv : ∀ s', gOf (σOf (tc eq .ta s') lf.S) E0 31 = g 31 + BitVec.ofNat 64 8 ∧
            gOf (σOf (tc eq .ta s') lf.S) E0 44 = gOf (σOf (tc eq .ta s') lf.S) E0 31 + BitVec.ofNat 64 8 ∧
            gOf (σOf (tc eq .ta s') lf.S) E0 32 = g 32 := fun s' => by
          have hnx := (hsm s').2
          simp only [tNx, tMv, Bool.and_eq_true, beq_iff_eq] at hnx
          have e31 : gOf (σOf (tc eq .ta s') lf.S) E0 31 = g 31 + BitVec.ofNat 64 8 := by
            show (sv _ 31).eval E0 = _; rw [hnx.2.1.2]; exact e44
          refine ⟨e31, ?_, keeps_g hnx.2.1.1 (List.mem_singleton_self _)⟩
          show (sv _ 44).eval E0 = _
          rw [hnx.2.2, ev_add, ev_lit, show (Sym.var 44).eval E0 = g 44 from rfl, e44, e31]
        refine .done _ <| go .ta hi (by decide) (by rw [ite_f (by decide)]; omega) hsm (fun s' => (hmv s').1)
          (fun s' _ => (hmv s').2.1) (fun s' => ⟨by omega, ?_, (hmv s').2.1⟩)
        rw [(hmv s').2.2, kp _ _ (hsm s').1 20 (by simp)]; exact hQa.2.1
      · have h2 : gi + 2 = n := by have := cnd hct; rw [cTv] at this; simpa using this
        obtain ⟨hi, hsm⟩ := gh .en hgo
        refine .done _ <| go .en hi (by decide) (by rw [ite_t rfl]; omega) hsm (fun s' => ?_)
          (fun s' h => by rcases h with h | h <;> cases h) (fun s' => show gi + 1 + 1 = n by omega)
        have hnx := (hsm s').2
        simp only [tNx, tMv, Bool.and_eq_true, beq_iff_eq] at hnx
        show (sv _ 31).eval E0 = _
        rw [hnx.2, ev_add, ev_lit, show (Sym.var 44).eval E0 = g 44 from rfl, e44]
        exact BitVec.add_zero _
    | en =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨hi, hz⟩ := h
      have hfin : gi + 1 = n := hQ
      set x := ys.getD 0 0 with hx
      set kk' := kk + if qOf eq p x then 1 else 0 with hkk'
      have he := hz (decide (kk' = 0)) (by cases decide (kk' = 0) <;> simp)
      obtain ⟨hPt, g30, hkp, -, h40n⟩ := turn_leaf hpre hS hA hT hroom hs h36 h47 hm he
      obtain ⟨hML, hperm, hsplit⟩ := cyc_last hT.cyc hfin
      have hk' : kk' ≤ n := by rw [hkk']; split <;> omega
      refine .done _ <| .inr ⟨decide (kk' = 0), _, to_bk hpre hS hA (tc_rs0 eq .en s) (tc_rs1 eq .en s)
        (tc_labels eq .en s) (tc_dirty' eq .en s) hm (by rw [hpc, hi, bkc_i eq (decide _)]) (tLeaf_parts he).1
        (turn_lim hT hroom h36) ⟨σc, pre, p, ys, _, kk', hPt, hperm, hsplit,
          by rw [cyc_length, hT.cyc.len]; exact hk', by simp, g30, fun hz0 => h40n ?_⟩, hkp 21 (by simp)⟩
      rw [hz0]; cases eq <;> rfl
  | _ => rw [hst] at h; exact absurd h (by simp)

/-- **The partition's turns**: from a turn's cut, the pivot's swap back with the partition done, ghost 21 kept; by
induction on the room the gap's address has left. -/
theorem part_loop (hp : Placed code k) (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {eq : Bool} :
    ∀ (μ : Nat) (t : TK) (s : Bool) (g : Nat → BitVec 64) (st : MachineState), 2 ^ 64 - (g 31).toNat < μ →
      AtQ 8 F k S σ xs m0 (tc eq t s) (PT rt S L σ xs m0 eq t s) g st →
      Eventually (step1 Host.exe) (fun st' => ∃ z g', AtQ 8 F k S σ xs m0 (bkc eq z) (PBk rt S L σ xs m0 eq z) g' st' ∧
        g' 21 = g 21) st := by
  intro μ
  induction μ with
  | zero => intro _ _ _ _ h; omega
  | succ μ ih =>
    intro t s g st hlt hA
    refine (turn_step hp hpre hS hA).bind fun st1 h => ?_
    rcases h with ⟨t', s', g', hA', e', hlt'⟩ | ⟨z, g', hA', e'⟩
    · have := (g' 31).isLt
      exact (ih t' s' g' st1 (by omega) hA').mono fun _ ⟨z, g'', h, e⟩ => ⟨z, g'', h, e.trans e'⟩
    · exact .done _ ⟨z, g', hA', e'⟩

end

end

end ProverAsm.Bus.X64.Sort.QsU
