module

public import ProverAsm.Bus.X64.Sort.QsK.SsLeaf

/-!
# The small sort inlined in a quicksort: a cut's regions by their place

A cut of the frame's top has its regions past the frame in `cur` or in the scratch's area (`Ss.Parts D`). A `Loc`
names such a part by its byte: of the slice (above `pre`), or of the scratch's area from `D` below the entry's RSP.
`to_topL` is `Ss.to_topc` (the cut's bounds as hypotheses) for a cut whose regions are the parts `locs`, each inside (`Loc.Ok`) and two apart unless
both read only (`LocsOk`): the regions' conditions then follow from the parts' numbers.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.Ss

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-- A part of the slice from its byte `o`, or of the scratch's area from its byte `o`. -/
inductive Loc where
  | sl (o : Nat)
  | stk (o : Nat)

/-- The part's address, the scratch's area `D` below the entry's RSP. -/
def Loc.addr (m0 : MachineData) (D : Nat) : Loc → BitVec 64
  | .sl o => reg m0 .rdi + BitVec.ofNat 64 o
  | .stk o => rspOf m0 - BitVec.ofNat 64 D + BitVec.ofNat 64 o

/-- `n ≥ 1` bytes from the part, in `cur` past `pre` or in the scratch's area, up to the frame's top. -/
def Loc.Ok (D : Nat) (xs pre : List T) : Loc → Nat → Prop
  | .sl o, n => 0 < n ∧ 16 * pre.length ≤ o ∧ o + n ≤ 16 * xs.length
  | .stk o, n => 0 < n ∧ o + n + 48 ≤ D

/-- Two parts apart: one of the slice and one of the scratch's area always, two of one by their bytes. -/
def Loc.Disj : Loc → Nat → Loc → Nat → Prop
  | .sl a, n, .sl b, m => a + n ≤ b ∨ b + m ≤ a
  | .stk a, n, .stk b, m => a + n ≤ b ∨ b + m ≤ a
  | _, _, _, _ => True

/-- The parts `locs`, each inside, two apart unless both read only (`ro`, by region). -/
def LocsOk (D : Nat) (xs pre : List T) (ro : List Nat) (locs : List (Loc × Nat)) : Prop :=
  (∀ p ∈ locs, p.1.Ok D xs pre p.2) ∧ ∀ i j (hi : i < locs.length) (hj : j < locs.length), i < j →
    (i + 1 ∉ ro ∨ j + 1 ∉ ro) → Loc.Disj locs[i].1 locs[i].2 locs[j].1 locs[j].2

section
variable [Host] {Le : T → T → Prop} {rt : Runtime} {S L D : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- A part's address as a number. -/
theorem Loc.addr_nat (hpre : Pre Le rt S L σ xs m0) (hD : D ≤ S) {l : Loc} {pre : List T} {n : Nat}
    (h : l.Ok D xs pre n) : (l.addr m0 D).toNat = match l with
      | .sl o => (reg m0 .rdi).toNat + o
      | .stk o => (rspOf m0).toNat - D + o := by
  obtain ⟨hS0, hS1, hend, -⟩ := nums hpre
  cases l with
  | sl o => exact toNat_add_ofNat _ _ (by simp only [Loc.Ok] at h; omega)
  | stk o =>
    simp only [Loc.Ok] at h
    show (rspOf m0 - BitVec.ofNat 64 D + BitVec.ofNat 64 o).toNat = _
    rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]

/-- A part is in `cur` or in the scratch's area. -/
theorem Loc.part (hpre : Pre Le rt S L σ xs m0) (hD : D ≤ S) {l : Loc} {pre : List T} {n : Nat}
    (h : l.Ok D xs pre n) : 0 < n ∧ (InCur xs m0 pre (l.addr m0 D) n ∨ InScr D m0 (l.addr m0 D) n) := by
  have ha := Loc.addr_nat hpre hD h
  cases l with
  | sl o => simp only [Loc.Ok] at h ha; exact ⟨h.1, .inl (by unfold InCur; rw [ha]; omega)⟩
  | stk o =>
    obtain ⟨hS0, -⟩ := nums hpre
    simp only [Loc.Ok] at h ha; exact ⟨h.1, .inr (by unfold InScr; rw [ha]; omega)⟩

/-- Two parts apart. -/
theorem Loc.apart (hpre : Pre Le rt S L σ xs m0) (hD : D ≤ S) {l l2 : Loc} {pre : List T} {n n2 : Nat}
    (h1 : l.Ok D xs pre n) (h2 : l2.Ok D xs pre n2) (h : Loc.Disj l n l2 n2) :
    Apart (l.addr m0 D) n (l2.addr m0 D) n2 ∧ Apart (l2.addr m0 D) n2 (l.addr m0 D) n := by
  obtain ⟨hS0, hS1, hend, hap⟩ := nums hpre
  have ha1 := Loc.addr_nat hpre hD h1
  have ha2 := Loc.addr_nat hpre hD h2
  unfold Apart
  cases l <;> cases l2 <;> simp only [Loc.Ok, Loc.Disj] at h1 h2 h ha1 ha2 <;> rw [ha1, ha2] <;> omega

/-- **A leaf to a cut of parts**: `Ss.to_topc` for a cut whose regions past the frame are the parts `locs`, all born;
the cut's regions then in `cur` or the scratch's area. -/
theorem to_topL {k : Nat} (hpre : Pre Le rt S L σ xs m0) (hS : 848 ≤ S) {pre : List T} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : AtQ 16 48 k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, 56)) (hAd : A.dirty = [(0, 0, 48)])
    (hAp : Parts D xs m0 pre A g) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 (σOf B Sy) A B 1 Sy (limOf A) = true)
    (hB0 : B.rs[0]? = some (17, 56)) (hBd : B.dirty = [(0, 0, 48)])
    (hborn : ∀ r, 1 ≤ r → r < B.rs.length → r ∈ B.born) {locs : List (Loc × Nat)}
    (hR : (B.regions (gOf (σOf B Sy) (A.envAt k g st.data))).drop 1 = locs.map fun p => (p.1.addr m0 D, p.2))
    (hlo : LocsOk D xs pre B.ro locs)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf (σOf B Sy) (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf (σOf B Sy) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf (σOf B Sy) (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf (σOf B Sy) (A.envAt k g st.data)) st'.data) (hD : D ≤ 848 := by decide) :
    AtQ 16 48 k S σ xs m0 B P' (gOf (σOf B Sy) (A.envAt k g st.data)) st' ∧
      Parts D xs m0 pre B (gOf (σOf B Sy) (A.envAt k g st.data)) := by
  set g' := gOf (σOf B Sy) (A.envAt k g st.data)
  have hget : ∀ r, 1 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
      ∃ (hr : r - 1 < locs.length), b = locs[r - 1].1.addr m0 D ∧ n = locs[r - 1].2 ∧
        locs[r - 1].1.Ok D xs pre locs[r - 1].2 := by
    intro r hr b n hb
    have h1 : (B.regions g')[r]? = ((B.regions g').drop 1)[r - 1]? := by
      rw [List.getElem?_drop]; congr 1; omega
    rw [h1, hR, List.getElem?_map] at hb
    have hlt : r - 1 < locs.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
    rw [List.getElem?_eq_getElem hlt] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    exact ⟨hlt, hb.1.symm, hb.2.symm, hlo.1 _ (List.getElem_mem hlt)⟩
  have hparts : Parts D xs m0 pre B g' := fun r hr b n hb => by
    obtain ⟨hlt, rfl, rfl, hO⟩ := hget r hr b n hb
    exact Loc.part hpre (by omega) hO
  have h17 : g' 17 = g 17 := by
    show (sv _ 17).eval _ = _; rw [sv_low2 hok (by decide)]; rfl
  refine ⟨to_cutS hpre (by omega) hA hA0 (fun q hq => by rw [hAd] at hq; exact List.mem_singleton.mp hq) hm hpc hok
    (limOk_of_parts hpre hS hA0 hAp hD) hB0 hBd h17 (fun r hr b n hb => ?_)
    (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_) hal hbd hP, hparts⟩
  · obtain ⟨hlt, rfl, rfl, hO⟩ := hget r hr b n hb
    have hrs : r < B.rs.length := by
      have := congrArg List.length hR
      simp only [List.length_drop, List.length_map, Cut.regions] at this
      omega
    obtain ⟨hn, h⟩ := Loc.part hpre (by omega) hO
    rcases h with h | h
    · exact (regOk_of_sl hpre (h.sl hpre) hn (hborn r hr hrs)).s
    · exact regOk_of_stk hpre (h.stk hpre hS hD) hn (hborn r hr hrs)
  obtain ⟨hlt, rfl, rfl, hO⟩ := hget r hr b n hb
  obtain ⟨hlt2, rfl, rfl, hO2⟩ := hget r2 hr2 b2 n2 hb2
  rcases Nat.lt_or_gt_of_ne (show r - 1 ≠ r2 - 1 by omega) with h | h
  · refine (Loc.apart hpre (by omega) hO hO2 (hlo.2 _ _ hlt hlt2 h ?_)).1
    rw [show r - 1 + 1 = r by omega, show r2 - 1 + 1 = r2 by omega]; exact hro
  · refine (Loc.apart hpre (by omega) hO2 hO (hlo.2 _ _ hlt2 hlt h ?_)).2
    rw [show r - 1 + 1 = r by omega, show r2 - 1 + 1 = r2 by omega]; exact hro.symm

end

end

end ProverAsm.Bus.X64.Sort.QsK.Ss
