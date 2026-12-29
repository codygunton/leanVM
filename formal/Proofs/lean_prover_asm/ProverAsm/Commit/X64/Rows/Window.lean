module

public import ProverAsm.Commit.X64.Rows.SubsRun

/-!
# `rows`: one window into a block of words

A cut of `rows` with one window: the seven regions, and `w` words of a block `g 24` of `ps.length` words, from word `a`
on (region 7, born, at ghost 33). `PlacesF f` says that the block holds the words `f`.

- `win_load`: a load in the window.
- `win_leaf`: the block after a leaf that writes some of the window's words.
- `to_win`: the edge to a cut with a window.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- A cut with one window of `w` words. -/
def WinOk (w : Nat) (c : Cut2) : Bool := Std1 c && c.rs == rs1 ++ [(33, 8 * w)] && c.born == [7]

section
variable [Host] {k : Nat} {rt : Runtime} {S N n : Nat} {σ0 : RtState} {ps : List Nat} {xs : List K}
  {wp : BitVec 64} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState} {f f' : Nat → Nat} {w a : Nat}

omit [Host] in
theorem WinOk.std (h : WinOk w c = true) : Std1 c = true ∧ c.rs = rs1 ++ [(33, 8 * w)] ∧ c.born = [7] := by
  simp only [WinOk, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **A load in the window.** -/
theorem win_load (hc : WinOk w c = true) (h33 : g 33 = off (g 24) (8 * a))
    (hp : PlacesF rt σ0 m0 ps.length f ps.length (g 24) st.data) {t : Nat} (ht : a + t < ps.length) :
    (Sym.load 7 (8 * t) 8).eval (c.envAt k g st.data) = BitVec.ofNat 64 (f (a + t)) := by
  obtain ⟨-, hrs, -⟩ := WinOk.std hc
  have b7 : (c.envAt k g st.data).base 7 = off (g 24) (8 * a) := by
    rw [← h33]
    exact Env.base_eq (n := 8 * w) (by show (c.regions g)[7]? = _; rw [Cut.regions_get, hrs]; rfl)
  refine load_usize b7 ?_
  rw [off, off, addr_add, ← Nat.mul_add]
  exact hp.2 _ ht

/-- **The block after a leaf**: the words of the window that the leaf writes, and the others as before. -/
theorem win_leaf (hW : ArmPre rt S σ0 N n ps xs wp m0) (hS : 608 ≤ S) (hc : WinOk w c = true) (hw0 : 0 < w)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (h33 : g 33 = off (g 24) (8 * a))
    (ha : a + w ≤ ps.length) (hp : PlacesF rt σ0 m0 ps.length f ps.length (g 24) st.data)
    (hf : ∀ j < ps.length, f' j < 2 ^ 64) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : WriteOk 7 [1] c lim = true) (hout : ∀ j < ps.length, j < a ∨ a + w ≤ j → f' j = f j)
    (hin : ∀ t < w, (∀ u < 8, findWrite 7 (8 * t + u) Sy.mem = none) ∧ f' (a + t) = f (a + t) ∨
      ∃ v, (∀ u < 8, findWrite 7 (8 * t + u) Sy.mem = some (v, u)) ∧
        v.eval (c.envAt k g st.data) = BitVec.ofNat 64 (f' (a + t))) :
    PlacesF rt σ0 m0 ps.length f' ps.length (g 24) st1.data := by
  obtain ⟨hc1, hrs, -⟩ := WinOk.std hc
  have hC := hW.ctx hS
  have hstd := hW.std7' hS hc1 hA
  have hcl := hW.cnt_lt
  obtain ⟨⟨h0, h8, σ, hrt, hlive, hnb⟩, hlow⟩ := hp
  have hsub := NewBlk.sub hnb (o := 8 * a) (n' := 8 * w) (by omega) (by omega)
  have hga : GotApart (g 24) (8 * ps.length) := hrt.1.2.2.2.1 _ (by rw [hlive]; exact List.mem_cons_self)
  have h33' : g 33 = g 24 + BitVec.ofNat 64 (8 * a) := h33
  have hreg7 : (c.envAt k g st.data).regions[7]? = some (g 33, 8 * w) := by
    show (c.regions g)[7]? = _
    rw [Cut.regions_get, hrs]; rfl
  have hrt1 : RtOk rt σ0 m0 σ st1.data := rtOk_leaf hC hA hstd hm hw hl hrt fun r hr b z hb => by
    obtain ⟨-, rfl, rfl⟩ := region8 hrs hr hb
    rw [h33']
    exact ⟨by omega, gotApart_sub hga (by omega) (by omega), fun j hj => (hsub.2.2 j hj).2⟩
  refine ⟨⟨h0, h8, σ, hrt1, hlive, hnb.kept (hm.kept_ro hA.wf)⟩, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j a with h | h
  · rw [hout j hj (.inl h)]
    refine UsizeAt.of_eq (hlow j hj) fun u hu => ?_
    rw [off, addr_add]
    refine hm.sameOutside_within hA.wf hw _ fun hin => ?_
    obtain ⟨r, hr, b, z, hb, t, ht, he⟩ := lim_new hC hstd hl hin (hnb.2.2 _ (by omega)).1
    obtain ⟨-, rfl, rfl⟩ := region8 hrs hr hb
    have hnw := hnb.2.1
    unfold NoWrap at hnw
    rw [h33', addr_add] at he
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  rcases Nat.lt_or_ge j (a + w) with h1 | h1
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have ht : t < w := by omega
    rcases hin t ht with ⟨hno, he⟩ | ⟨v, hfw, hev⟩
    · rw [he]
      refine UsizeAt.of_eq (hlow (a + t) hj) fun u hu => ?_
      have h7 := hm.mem 7 (g 33) (8 * w) hreg7 (8 * t + u) (by omega)
      unfold memByte at h7
      rw [hno u hu] at h7
      rw [off, addr_add, show 8 * (a + t) + u = 8 * a + (8 * t + u) by omega, ← addr_add, ← h33']
      exact h7
    · have hu := usize_leaf (off := 8 * t) (v := v) hm hreg7 (by omega) hfw
      rw [hev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hf _ hj), h33', addr_add, ← Nat.mul_add] at hu
      exact hu
  · rw [hout j hj (.inr h1)]
    refine UsizeAt.of_eq (hlow j hj) fun u hu => ?_
    rw [off, addr_add]
    refine hm.sameOutside_within hA.wf hw _ fun hin => ?_
    obtain ⟨r, hr, b, z, hb, t, ht, he⟩ := lim_new hC hstd hl hin (hnb.2.2 _ (by omega)).1
    obtain ⟨-, rfl, rfl⟩ := region8 hrs hr hb
    have hnw := hnb.2.1
    unfold NoWrap at hnw
    rw [h33', addr_add] at he
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- **The block after a leaf that writes no window**, from a cut without one. -/
theorem nowin_leaf (hW : ArmPre rt S σ0 N n ps xs wp m0) (hS : 608 ≤ S) (hc : Std1 c = true) (hrs : c.rs.length ≤ 7)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (hp : PlacesF rt σ0 m0 ps.length f ps.length (g 24) st.data) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : WriteOk 7 [1] c lim = true) : PlacesF rt σ0 m0 ps.length f ps.length (g 24) st1.data := by
  have hC := hW.ctx hS
  have hstd := hW.std7' hS hc hA
  have hno := no_reg (g := g) hrs
  obtain ⟨⟨h0, h8, σ, hrt, hlive, hnb⟩, hlow⟩ := hp
  refine ⟨⟨h0, h8, σ, rtOk_leaf hC hA hstd hm hw hl hrt fun r hr b z hb => ?_, hlive,
    hnb.kept (hm.kept_ro hA.wf)⟩, fun j hj => UsizeAt.of_eq (hlow j hj) fun u hu => ?_⟩
  · rw [show (c.envAt k g st.data).regions[r]? = none from hno r hr] at hb
    cases hb
  · rw [off, addr_add]
    refine hm.sameOutside_within hA.wf hw _ fun hin => ?_
    obtain ⟨r, hr, b, z, hb, -⟩ := lim_new hC hstd hl hin (hnb.2.2 _ (by omega)).1
    rw [hno r hr] at hb
    cases hb

/-- **To a cut with a window.** -/
theorem to_win (hW : ArmPre rt S σ0 N n ps xs wp m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true) {Sy : SState}
    {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {B : Cut2}
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs c B 7 Sy lim = true) (ht : LimB c lim = true) (hB : WinOk w B = true) (hw0 : 0 < w)
    (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = []) (hgk : GhostsKept σs [] keep7 = true)
    {al : List (Sym × Nat × Int)} (hal : B.aliases = (.ptr 0 616, 6, 0) :: al)
    (h33 : gOf σs (c.envAt k g st.data) 33 = off (gOf σs (c.envAt k g st.data) 24) (8 * a))
    (hal1 : ∀ q ∈ al, q.2.1 = 7 ∧ q.1.eval (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data) =
      off (gOf σs (c.envAt k g st.data) 24) (8 * a) + BitVec.ofInt 64 q.2.2)
    (ha : a + w ≤ ps.length)
    (hp : PlacesF rt σ0 m0 ps.length f ps.length (gOf σs (c.envAt k g st.data) 24) st1.data)
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf σs (c.envAt k g st.data)) st1.data) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' (gOf σs (c.envAt k g st.data)) st1 (rtRel σ0.own) := by
  obtain ⟨hB1, hrs, hbn⟩ := WinOk.std hB
  have hcl := hW.cnt_lt
  obtain ⟨⟨-, -, σ, -, -, hnb⟩, -⟩ := hp
  have hsub := NewBlk.sub hnb (o := 8 * a) (n' := 8 * w) (by omega) (by omega)
  rw [show gOf σs (c.envAt k g st.data) 24 + BitVec.ofNat 64 (8 * a) = gOf σs (c.envAt k g st.data) 33 from h33.symm]
    at hsub
  refine to_edge hA hc hm hpc hok ht hB1 hd hbd hgk hal (fun q hq => ?_)
    (fresh_new hW hS (gr := 33) (z := 8 * w) (by omega) hB1 hrs hbn
      ((fix7 hA hc).kept fun j hj => ghostsKept_gOf hgk hj) hsub) hP
  obtain ⟨h7, he⟩ := hal1 q hq
  have b7 : (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data).base 7 = gOf σs (c.envAt k g st.data) 33 :=
    Env.base_eq (n := 8 * w) (by show (B.regions _)[7]? = _; rw [Cut.regions_get, hrs]; rfl)
  rw [he, h7, b7, h33]

end

end

end ProverAsm.Commit.X64.Rows
