module

public import ProverAsm.Commit.X64.RebuildNext.Alloc
public import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `Rebuild::new`'s iterator: one pass of a copy loop, and the return

`copy` is a pass of a loop of `w` elements: the block's next `w` words are the group rows. `cov9` puts the block's bytes
in the runtime's. `fin` is the return with an item (`NextSome`), from the last pass of any of the three loops.
-/

namespace ProverAsm.Commit.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (NewBlk RtOk bytes_of_usizeAt usizeAt_of_bytes usize_leaf)
open ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Commit.X64.RunLayers (and64)

set_option Elab.async false

@[expose] public section

/-- The word a loop writes for element `t` of its pass. -/
def rowS (fl : Bool) (t : Nat) : Sym :=
  if fl then .bin .and .W64 (.load 8 (8 * t) 8) (.var 37) else .bin .and .W64 (.var 37) (.load 8 (8 * t) 8)

/-- The item's words, and no write to the iterator or to the counter. -/
abbrev ItemW (Sy : SState) : Prop :=
  (∀ s < 8, findWrite 1 (0 + s) Sy.mem = some (.var 26, s)) ∧
    (∀ s < 8, findWrite 1 (8 + s) Sy.mem = some (.var 38, s)) ∧
    (∀ s < 8, findWrite 1 (16 + s) Sy.mem = some (.bin .shr .W64 (.var 29) (.var 27), s)) ∧
    (∀ s < 8, findWrite 1 (24 + s) Sy.mem = some (.var 32, s)) ∧
    (∀ s < 8, findWrite 1 (32 + s) Sy.mem = some (.var 34, s)) ∧
    (∀ s < 8, findWrite 1 (40 + s) Sy.mem = some (.var 32, s)) ∧ (∀ s < 8, findWrite 2 (0 + s) Sy.mem = none) ∧
    (∀ s < 8, findWrite 2 (8 + s) Sy.mem = none) ∧ ∀ s < 8, findWrite 4 (0 + s) Sy.mem = none

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : NextArgs} {m0 : MachineData}
  {g : Nat → BitVec 64} {st st' : MachineState} {i n r w j : Nat} {rs : List (Reg64 × Sym)}
  {vs : List (RegMm × List Sym)}

/-- **A pass of a copy loop.** -/
theorem copy (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) (hn : n = 8 * w) (hw0 : 0 < w)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) (cL i n rs vs) (PL rt σ0 m0 a r w j) g st (rtRel σ0.own))
    {Sy : SState} (hm : Match ((cL i n rs vs).envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : lim.all (fun q => q.1 == 1 || q.1 == 9 && decide (0 ≤ q.2.1)) = true)
    (hlok : WriteOk 8 [1, 2, 4] (cL i n rs vs) lim = true) (hd : LimN (cL i n rs vs) (cL i n rs vs).dirty = true)
    (fl : Bool) (hv : ∀ t < w, ∀ s < 8, findWrite 9 (8 * t + s) Sy.mem = some (rowS fl t, s)) :
    Blk rt σ0 m0 a r (g 34) (j + w) st'.data := by
  obtain ⟨hr, hfx, -, hj, h37, -, -, h40, h41, hdf, hne, hal, σr, hrt, hlv, hnb, hwd⟩ := hA.p
  have hx := (fixD_parts hfx).1
  have hle : j + w ≤ r := Nat.le_trans hj (Nat.mul_div_le r w)
  have hrl := hr.2.1
  subst hn
  let env := (cL i (8 * w) rs vs).envAt k g st.data
  have hs8 : SrcBlk a j w (g 40) := ⟨hw0, by omega, h40⟩
  have hr8 : env.regions[8]? = some (g 40, 8 * w) := rfl
  have hr9 : env.regions[9]? = some (g 41, 8 * w) := rfl
  have hC := ctx hpre hS
  have hnw : (g 34).toNat + 8 * r ≤ 2 ^ 64 := hnb.2.1
  have h41n : (g 41).toNat = (g 34).toNat + 8 * j := by rw [h41]; exact toNat_add_ofNat _ _ (by omega)
  have hsub := hnb.sub (o := 8 * j) (n' := 8 * w) (by omega) (by omega)
  rw [← h41] at hsub
  have hrt' : RtOk rt σ0 m0 σr st'.data := by
    refine rtOk_leaf hC hA (std_cut hpre hS hA.fixed hx rfl) hm hw hlok hrt fun t ht b n h => ?_
    have hlt : t < 10 := regions_lt (B := (cL i (8 * w) rs vs).toCut) h
    rcases show t = 8 ∨ t = 9 by omega with rfl | rfl
    · rw [hr8] at h
      cases h
      exact hs8.safe hpre hS hrt
    · rw [hr9] at h
      cases h
      refine ⟨?_, fun l hl s hs hin => ?_, fun s hs => (hsub.2.2 s hs).2⟩
      · have := (hs8.safe hpre hS hrt).1; omega
      · exact hrt.rtAt.2.2.2.1 (g 34, 8 * r) (by rw [hlv]; exact List.mem_cons_self) l hl s hs
          (inRange_sub hin (by dsimp only; omega) (by dsimp only; omega))
  refine ⟨(df_leaf hm).trans hdf, hne, hal, σr, hrt', hlv, hnb.kept (hm.kept_ro hA.wf), fun u hu => ?_⟩
  rcases Nat.lt_or_ge u j with huj | huj
  · -- a word of an earlier pass
    refine ProverAsm.Bus.X64.LayoutTables.UsizeAt.of_eq (hwd u huj) fun s hs => ?_
    have hun : (g 34 + BitVec.ofNat 64 (8 * u) + BitVec.ofNat 64 s).toNat = (g 34).toNat + 8 * u + s := by
      rw [addr_add, toNat_add_ofNat _ _ (by omega)]; omega
    refine (hm.sameOutside_within hA.wf hw) _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
    have hlq := List.all_eq_true.mp hlok q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlq
    have hb' : ((cL i (8 * w) rs vs).regions g)[q.1]? = some (b, sz) := hb
    rw [sizeAt_of hb'] at hlq
    have hq1 := List.all_eq_true.mp hl q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hq1
    rcases hq1 with h9 | ⟨h9, -⟩
    · rw [h9, regions8 hpre hA.fixed hx rfl (by decide)] at hb'
      cases hb'
      have hmem := (mem_rw_ro hpre).1 (a.out, 48) (by simp [NextArgs.rw])
      have hlq2 := hlq.2
      obtain ⟨t, ht, he⟩ := addr_of_range (b := a.out)
        (a := g 34 + BitVec.ofNat 64 (8 * u) + BitVec.ofNat 64 s) (n := 48) (by omega) (by omega)
      have hnew := (hnb.2.2 (8 * u + s) (by omega)).1
      rw [← addr_add, he] at hnew
      exact (hmem.mine hpre hS ht).not_unm (hnew.resolve_left (hmem.2.2.1 t ht))
    · rw [h9] at hb
      rw [hr9] at hb
      cases hb
      omega
  · -- a word of this pass
    obtain ⟨t, ht, rfl⟩ : ∃ t, t < w ∧ u = j + t := ⟨u - j, by omega, by omega⟩
    have h := usize_leaf (off := 8 * t) hm hr9 (by omega) (hv t ht)
    have hload : env.load 8 (8 * t) 8 = BitVec.ofNat 64 (a.el (j + t)) :=
      load_el hpre hS hA hx rfl hd (r := 8) hr8 hs8 ht
    have hel := el_lt hpre (i := j + t) (by omega)
    have hval : (rowS fl t).eval env = BitVec.ofNat 64 (a.el (j + t) % 2 ^ a.g) := by
      unfold rowS
      cases fl
      · show BinOp.apply .and .W64 (g 37) (env.load 8 (8 * t) 8) = _
        rw [hload, h37, and64, row_eval hel (g_lt hpre)]
      · show BinOp.apply .and .W64 (env.load 8 (8 * t) 8) (g 37) = _
        rw [hload, h37, and64, BitVec.and_comm, row_eval hel (g_lt hpre)]
    rw [hval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hel), h41, addr_add,
      ← Nat.mul_add] at h
    exact h

/-- **The dirty bytes of a copy loop**, at a cut without its region `9`: the block's bytes are the runtime's. -/
theorem cov9 (hn : n = 8 * w) (hw0 : 0 < w)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) (cL i n rs vs) (PL rt σ0 m0 a r w j) g st (rtRel σ0.own))
    {B : Cut2} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {d : MachineData}
    (hc : (((cL i n rs vs).dirty ++ lim).filter (·.1 != 9)).all (covered σ [] (cL i n rs vs) B) = true)
    (hs : (((cL i n rs vs).dirty ++ lim).filter (·.1 == 9)).all
      (fun q => decide (q.2.2 ≤ sizeAt (cL i n rs vs).toCut 9)) = true) :
    ∀ x, InLim ((cL i n rs vs).envAt k g st.data) ((cL i n rs vs).dirty ++ lim) x →
      InLim (B.envAt k (gOf σ ((cL i n rs vs).envAt k g st.data)) d) B.dirty x ∨
        Hp σ0 m0 (gOf σ ((cL i n rs vs).envAt k g st.data)) x := by
  obtain ⟨-, -, -, hj, -, -, -, -, h41, -, -, -, σr, -, -, hnb, -⟩ := hA.p
  have hle : j + w ≤ r := Nat.le_trans hj (Nat.mul_div_le r w)
  subst hn
  have hsub := hnb.sub (o := 8 * j) (n' := 8 * w) (by omega) (by omega)
  rw [← h41] at hsub
  exact fun x hx => ProverAsm.Bus.X64.Coarsen.cov_blk (σ := σ) (ex := []) (B := B) (r := 9) (b := g 41) (n := 8 * w)
    (fun _ _ => rfl) hc hs rfl (Hb := Hp σ0 m0 (gOf σ ((cL i (8 * w) rs vs).envAt k g st.data)))
    (fun s hs => (hsub.2.2 s hs).1) hx

/-- **The return with an item.** -/
theorem fin (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) (cL i n rs vs) (PL rt σ0 m0 a r w j) g st (rtRel σ0.own))
    {Sy : SState} (hm : Match ((cL i n rs vs).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((cL i n rs vs).envAt k g st.data)))
    {lim : List (Nat × Nat × Nat)} (hex : exitOk 80 (cL i n rs vs).toCut Sy (.var 16) lim = true)
    (hlim : LimN (cL i n rs vs) ((cL i n rs vs).dirty ++ lim) = true) (hit : ItemW Sy)
    (hb : Blk rt σ0 m0 a r (g 34) r st'.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ NextPost rt S σ0 a m0 st'.data := by
  obtain ⟨hr, hfx, -⟩ := hA.p
  obtain ⟨hx, h29, h32, h35, h36, h38⟩ := fixD_parts hfx
  have hg := ghost hx
  have hC := ctx hpre hS
  obtain ⟨h0, hle, hn0, h8⟩ := run_lt hpre hS hr
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hex
  obtain ⟨hdf, hne, hal, σr, hrt, hlv, hnb, hwd⟩ := hb
  obtain ⟨w0, w8, w16, w24, w32, w40, n0, n8, nc⟩ := hit
  let env := (cL i n rs vs).envAt k g st.data
  have hR : ∀ {t}, t < 8 → env.regions[t]? = (Rg a m0)[t]? := fun ht => regions8 hpre hA.fixed hx rfl ht
  have item : ∀ {o v x}, (∀ s < 8, findWrite 1 (o + s) Sy.mem = some (v, s)) → o + 8 ≤ 48 →
      v.eval env = BitVec.ofNat 64 x → x < 2 ^ 64 →
        UsizeAt st'.data.dmem (off a.out o) x := fun {o v x} hw ho hv hx => by
    have := usize_leaf (off := o) hm (hR (t := 1) (by decide)) ho hw
    rwa [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  have kept : ∀ {t o v b sz}, t < 8 → (Rg a m0)[t]? = some (b, sz) → ⟨t, o, 8, .var v⟩ ∈ (cL i n rs vs).words →
      o + 8 ≤ sz → (∀ s < 8, findWrite t (o + s) Sy.mem = none) → UsizeAt st'.data.dmem (off b o) (g v).toNat :=
    fun {t o v b sz} ht hb hw ho hn => usizeAt_of_bytes fun s hs => by
      rw [off, addr_add]
      exact known_byte hA hm hw ((hR ht).trans hb) ho hn s hs
  have hel := el_lt hpre (i := 0) (by omega)
  have z : ∀ b : BitVec 64, off b 0 = b := fun b => BitVec.add_zero b
  have t64 : ∀ {x}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have u0 := item (x := a.n0) w0 (by decide) hg.2.2.2.2.2.2.2.1 (by omega)
  have u8 := item (x := a.n0 + r) w8 (by decide) h38 hn0
  have u16 := item (x := a.el 0 / 2 ^ a.g) w16 (by decide) (by
    show BinOp.apply .shr .W64 (g 29) (g 27) = _
    rw [h29, hg.2.2.2.2.2.2.2.2.1, coset_eval hel (g_lt hpre)]) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hel)
  have u24 := item (x := r) w24 (by decide) h32 (by omega)
  have u32 := item (x := (g 34).toNat) w32 (by decide) (by
    show g 34 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (g 34).isLt
  have u40 := item (x := r) w40 (by decide) h32 (by omega)
  have i0 := kept (t := 2) (v := 35) (by decide) rfl (by simp [cL, doneW]) (by decide) n0
  have i8 := kept (t := 2) (v := 36) (by decide) rfl (by simp [cL, doneW]) (by decide) n8
  have ic := kept (t := 4) (v := 38) (by decide) rfl (by simp [cL, doneW]) (by decide) nc
  rw [z] at u0 i0 ic
  rw [h35] at i0
  rw [h36, t64 (by have := len_lt hpre; omega)] at i8
  rw [h38, t64 hn0] at ic
  have hd := hrt.rtAt.2.1.2.1
  unfold LiveDisjoint at hd
  rw [hlv, List.pairwise_cons] at hd
  refine ⟨e1, e2, hdf, hrt.hole, .inr ⟨r, σr, g 34, hr, ⟨rtPost_saved e3 fun _ h => h, hrt.rtAt.1, hrt.rtAt.2.1, ?_,
    fun x h => ?_, hrt.rtAt.2.2, hrt.threads⟩, fun x h => hrt.own x h, hlv, ⟨⟨hnb.1, hnb.2.1,
    fun s hs => ⟨?_, (hnb.2.2 s hs).2,
      newBlk_not_stack hC hnb hs⟩⟩, by rw [hlv]; exact List.mem_cons_self, fun hmem => ?_⟩, hne, hal, u0, u8, u16, u24,
    u32, u40, i0, i8, ic, ⟨?_, fun s hs => ?_⟩⟩⟩
  · refine e4.mono fun x h => ?_
    rcases h with h | h | h | h
    · exact dirt hpre hS hA hx rfl hlim h
    · exact h.elim .inl fun h => .inr (.inr (.inr h))
    · exact (out_scratch hC h).elim .inl fun h => h.elim (fun h => .inr (.inl h)) fun h => absurd h not_inRegions_nil
    · exact .inr (.inr (.inr h))
  · exact (hrt.own x h).imp_right .inl
  · exact (hnb.2.2 s hs).1.imp_right .inl
  · have hap := hd.1 _ hmem
    unfold Apart at hap
    omega
  · rw [List.length_map, List.length_take, Nat.min_eq_left hle]
    exact hnb.2.1
  · rw [List.length_map, List.length_take, Nat.min_eq_left hle] at hs
    have := hwd s hs
    rw [List.getElem_map, List.getElem_take]
    rwa [show a.subs[s]'(by omega) = a.el s by simp [NextArgs.el, show s < a.subs.length by omega]]

end

end

end ProverAsm.Commit.X64.RebuildNext
