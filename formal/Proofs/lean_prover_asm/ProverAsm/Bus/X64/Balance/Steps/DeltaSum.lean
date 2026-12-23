module

public import ProverAsm.Bus.X64.Balance.Steps.DeltaLoop

/-!
# `prove_balance`'s groups: term `t` summed into entry `e`

Entry `e` of term `t`'s source (2128): its coefficient's limbs XORed with the term's, the sum (`limbW_add`). A limb
not zero, the entry kept (to 2087); all zero, the sum zero (`eq_zero_iff`) and the entry dropped by `swap_remove`: the
last entry read (2151 to 2153) and written over entry `e` (2153 to 2085).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term Source addTerm swapRemove)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq sub_eq)

@[expose] public section

/-- The XOR of two words. -/
theorem xor_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 y = BitVec.ofNat 64 (x ^^^ y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, toNat_ofNat_lt hx, toNat_ofNat_lt hy, toNat_ofNat_lt (Nat.xor_lt_two_pow hx hy)]

/-- **A term's coefficient replaced**: its source's words kept, the new coefficient's bytes at `24`. -/
theorem term_coef {d d' : DataMem} {a : BitVec 64} {s : Source} {c c' : LeanVM.Parameters.E} (h : TermAt d a (s, c))
    (hk : Moved d a d' a 24) (hc : BytesAt d' (off a 24) c'.toBytes) : TermAt d' a (s, c') := by
  refine ⟨?_, hc⟩
  obtain ⟨hs, -⟩ := h
  have e0 : Moved d a d' a 8 := hk.head (by omega)
  rcases s with _ | _ | _ <;> dsimp only at hs ⊢
  · exact ⟨usize_move hs.1 e0, usize_move hs.2 (hk.sub (by omega))⟩
  · exact ⟨usize_move hs.1 e0, usize_move hs.2.1 (hk.sub (by omega)), usize_move hs.2.2 (hk.sub (by omega))⟩
  · exact usize_move hs e0

/-- **Entry `e` summed**, `ts` with entry `e` the term `(u.1, ts[e].2 + u.2)`, the others kept. -/
theorem DeltaT.set {Ld : List (BitVec 64 × Nat)} {d d' : DataMem} {tp : BitVec 64} {tc : Nat} {ts : Array Term}
    (h : DeltaT Ld d tp tc ts) {e : Nat} {v : Term} (hv : TermAt d' (off tp (48 * e)) v)
    (hk : ∀ e' < ts.size, e' ≠ e → ∀ o < 48, d'.get? (off tp (48 * e') + BitVec.ofNat 64 o) =
      d.get? (off tp (48 * e') + BitVec.ofNat 64 o)) : DeltaT Ld d' tp tc (ts.setIfInBounds e v) := by
  obtain ⟨hs, h48, hb, ht⟩ := h
  refine ⟨by simp; omega, h48, hb, fun e' he' => ?_⟩
  have he2 : e' < ts.size := by simpa using he'
  by_cases hee : e = e'
  · subst hee
    rw [Array.getElem_setIfInBounds_self]
    exact hv
  · rw [Array.getElem_setIfInBounds_ne he2 hee]
    exact term_move (ht e' he2) fun o ho => hk e' he2 (Ne.symm hee) o ho

/-- An array's entry, as its `getD`. -/
theorem getElem_eq_getD {α : Type} {a : Array α} {k : Nat} (h : k < a.size) (d : α) : a[k] = a.getD k d := by
  unfold Array.getD
  exact (dite_eq_left h).symm

/-- **The entries of `swap_remove(e)`**, as the delta's terms in memory: entry `e` the last, the others kept. -/
theorem DeltaT.swap {Ld : List (BitVec 64 × Nat)} {d d' : DataMem} {tp : BitVec 64} {tc : Nat} {ts : Array Term}
    (h : DeltaT Ld d tp tc ts) {e : Nat} (he : e < ts.size)
    (hlast : TermAt d' (off tp (48 * e)) (ts.getD (ts.size - 1) default))
    (hk : ∀ e' < ts.size, e' ≠ e → ∀ o < 48, d'.get? (off tp (48 * e') + BitVec.ofNat 64 o) =
      d.get? (off tp (48 * e') + BitVec.ofNat 64 o)) : DeltaT Ld d' tp tc (swapRemove ts e) := by
  obtain ⟨hs, h48, hb, ht⟩ := h
  refine ⟨by rw [swapRemove_size]; omega, h48, hb, fun k hk' => ?_⟩
  have hk2 : k < ts.size - 1 := by rwa [swapRemove_size] at hk'
  rw [getElem_eq_getD hk' default, swapRemove_get he (by omega)]
  split
  · rename_i hke
    subst hke
    exact hlast
  · rename_i hke
    rw [← getElem_eq_getD (by omega)]
    exact term_move (ht k (by omega)) fun o ho => hk k (by omega) hke o ho

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **The sum written** (out of 2128): entry `e` the term `(u.1, ts[e].2 + u.2)` of term `t`'s source, the other
entries and the blocks of `Lf` and `L1` kept. -/
theorem sum_written (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2128 (BaseB rt S σ0 m0 a c2128 Q2128) g st)
    {σ : RtState} {L : List (BitVec 64 × Nat)} (hq : Q2128 σ L g st.data) {st' : MachineState}
    (hs' : StateB rt σ0 m0 a σ L st'.data) (hreg : RegOk σ0 S m0 c2128 entryB g L) {Sy : SState}
    (hm : Match (c2128.envAt k g st.data) Sy st'.data)
    (hws : Sy.mem = [⟨7, 40, 8, .bin .xor .W64 (.load 7 40 8) (.var 1002)⟩,
      ⟨7, 32, 8, .bin .xor .W64 (.load 7 32 8) (.var 1008)⟩, ⟨7, 24, 8, .bin .xor .W64 (.var 1004) (.load 7 24 8)⟩])
    (hw : writesWithin Sy (limOf Sy) = true) (hlim : LimOk c2128 entryB (limOf Sy) = true) :
    ∃ w i Ln ns p ks cap xs bs tq Ld Lf L1 j t e, L = Ld ++ Lf ++ L1 ∧
      DeltaC L1 Lf g st'.data w i Ln ns p ks cap xs bs tq j t ∧ CoefG g (uT bs j t).2 ∧
      g 1036 = BitVec.ofNat 64 (dts bs j t).size ∧
      g 32 = off (tq (j + 1)) (48 * t) ∧ g 40 = g 1035 ∧ g 31 = BitVec.ofNat 64 (dts bs j t).size ∧
      ∃ he : e < (dts bs j t).size, g 41 = BitVec.ofNat 64 (48 * e) ∧ g 119 = off (g 1035) (48 * e) ∧
      DeltaT Ld st'.data.dmem (g 1035) (g 1034).toNat
        ((dts bs j t).setIfInBounds e ((uT bs j t).1, (dts bs j t)[e].2 + (uT bs j t).2)) ∧
      dts bs j (t + 1) = (if (dts bs j t)[e].2 + (uT bs j t).2 = 0 then
        swapRemove ((dts bs j t).setIfInBounds e ((uT bs j t).1, (dts bs j t)[e].2 + (uT bs j t).2)) e
        else (dts bs j t).setIfInBounds e ((uT bs j t).1, (dts bs j t)[e].2 + (uT bs j t).2)) ∧
      ∀ q < 3, (c2128.envAt k g st.data).load 7 (24 + 8 * q) 8 = BitVec.ofNat 64 (limbW (dts bs j t)[e].2 q) := by
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, hL, hC, ⟨hD, h36⟩, hcf, h32, h40, h31, he, h41,
    h119, hsrc, hbef⟩ := hq
  subst hL
  have hB := hs'.2.2.1
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
  have hcap : e < (g 1034).toNat := by have := hD.1; omega
  have hb7 : (c2128.regions g)[7]? = some (off (g 1035) (48 * e), 48) := by
    rw [region7 (show c2128.rs = rsF ++ [(119, 48)] from rfl), h119]
  have h7 : (limOf Sy).all (fun r => r.1 == 0 || (r.1 == 7 && decide (r.2.2 ≤ 48))) = true := by
    rw [show limOf Sy = Sy.mem.map (fun w => (w.r, w.off, w.off + w.n)) from rfl, hws]
    decide
  have hkept := fun q hq hout => kept_slot h hS hA hreg hB hm hw hlim h7 hb7 (q := q) hq hout
  obtain ⟨hout1, hout2⟩ := out_slot hD hB.1 hnw hcap
  have hent := hD.entry (fun x hx => hnw x (by simp [hx])) hcap
  have hnw7 : NoWrap (off (g 1035) (48 * e)) 48 := by
    obtain ⟨x, hx, h1, h2⟩ := hent
    have := hnw x (by simp [hx])
    unfold NoWrap at this ⊢
    omega
  -- entry `e`'s words before
  have hb7e : (c2128.envAt k g st.data).base 7 = off (g 1035) (48 * e) := Env.base_eq hb7
  have hT := hD.2.2.2 e he
  rw [← hb7e] at hT
  obtain ⟨-, -, hlo⟩ := term_loads (env := c2128.envAt k g st.data) hT
  rw [hb7e] at hT
  -- the new coefficient
  have hwN : ∀ x ∈ Sy.mem, Newest Sy.mem x = true := fun x hx => by
    rw [hws] at hx ⊢
    revert x
    decide
  have u : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 48 → ⟨7, o, 8, v⟩ ∈ Sy.mem →
      UsizeAt st'.data.dmem (off (off (g 1035) (48 * e)) o) (v.eval (c2128.envAt k g st.data)).toNat :=
    fun ho hv => usize_w hm hb7 ho (hwN _ hv)
  have ⟨c0, c1, c2⟩ := hcf
  set c := (dts bs j t)[e].2 + (uT bs j t).2 with hc
  have hlim3 : ∀ q < 3, limbW (dts bs j t)[e].2 q ^^^ limbW (uT bs j t).2 q < 2 ^ 64 := fun q _ =>
    Nat.xor_lt_two_pow (limbW_lt _ q) (limbW_lt _ q)
  have hcb : BytesAt st'.data.dmem (off (off (g 1035) (48 * e)) 24) c.toBytes := by
    refine usize_e fun q hq => ?_
    rw [off_off]
    interval_cases q <;> rw [hc, limbW_add]
    · have := u (o := 24) (v := .bin .xor .W64 (.var 1004) (.load 7 24 8)) (by decide) (by rw [hws]; simp)
      rwa [show (Sym.bin .xor .W64 (.var 1004) (.load 7 24 8)).eval (c2128.envAt k g st.data) =
          g 1004 ^^^ (c2128.envAt k g st.data).load 7 24 8 from
          xor_eq _ _, c0, hlo 0 (by decide),
        xor_ofNat (limbW_lt _ 0) (limbW_lt _ 0), Nat.xor_comm, toNat_ofNat_lt (hlim3 0 (by decide))] at this
    · have := u (o := 32) (v := .bin .xor .W64 (.load 7 32 8) (.var 1008)) (by decide) (by rw [hws]; simp)
      rwa [show (Sym.bin .xor .W64 (.load 7 32 8) (.var 1008)).eval (c2128.envAt k g st.data) =
          (c2128.envAt k g st.data).load 7 32 8 ^^^ g 1008 from
          xor_eq _ _, c1, hlo 1 (by decide),
        xor_ofNat (limbW_lt _ 1) (limbW_lt _ 1), toNat_ofNat_lt (hlim3 1 (by decide))] at this
    · have := u (o := 40) (v := .bin .xor .W64 (.load 7 40 8) (.var 1002)) (by decide) (by rw [hws]; simp)
      rwa [show (Sym.bin .xor .W64 (.load 7 40 8) (.var 1002)).eval (c2128.envAt k g st.data) =
          (c2128.envAt k g st.data).load 7 40 8 ^^^ g 1002 from
          xor_eq _ _, c2, hlo 2 (by decide),
        xor_ofNat (limbW_lt _ 2) (limbW_lt _ 2), toNat_ofNat_lt (hlim3 2 (by decide))] at this
  have hf : ∀ o < 24, findWrite 7 o Sy.mem = none := by rw [hws]; decide
  have hkE : Moved st.data.dmem (off (g 1035) (48 * e)) st'.data.dmem (off (g 1035) (48 * e)) 24 := fun o ho => by
    rw [hm.mem 7 _ 48 hb7 o (by omega)]
    unfold memByte
    rw [hf o ho]
    rfl
  have hv : TermAt st'.data.dmem (off (g 1035) (48 * e)) ((uT bs j t).1, c) := by
    have hT' : TermAt st.data.dmem (off (g 1035) (48 * e)) ((uT bs j t).1, (dts bs j t)[e].2) := by
      rw [← hsrc]
      exact hT
    exact term_coef hT' hkE hcb
  refine ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, rfl,
    hC.keep (fun _ _ => rfl) (fun x hx => hnw x (by simp [hx]))
      (fun q hq => hkept q (inBlk3 (.inr (.inr hq))) (hout1 q (.inr hq)))
      (fun q hq => hkept q (inBlk3 (.inr (.inl hq))) (hout1 q (.inl hq))), hcf,
    h36, h32, h40, h31, he, h41, h119, ?_, by rw [dts_succ hC.2.2.2.1, addTerm_found he hsrc hbef], hlo⟩
  refine hD.set hv fun e' he' hne o ho => ?_
  have hle : e' < (g 1034).toNat := by have := hD.1; omega
  refine hkept _ (inBlk3 (.inl ((hD.entry (fun x hx => hnw x (by simp [hx])) hle).byte ?_ ho))) (hout2 e' hle hne o ho)
  obtain ⟨-, h48, hb, -⟩ := hD
  unfold NoWrap
  rcases hb with ⟨h0, -⟩ | ⟨-, rfl, -⟩
  · omega
  · have := hnw (g 1035, 48 * (g 1034).toNat) (by simp)
    unfold NoWrap at this
    dsimp only at this
    rw [off_toNat (by omega)]
    omega

/-- The ghosts of term `t`'s coefficient's limbs `0`, `1`, `2`: `16(%rsp)`, `64(%rsp)`, `32(%rsp)`. -/
def coefG : Nat → Nat
  | 0 => 1004
  | 1 => 1008
  | _ => 1002

omit [Host] in
/-- **Entry `e`'s sum zero** exactly when its limbs equal term `t`'s. -/
theorem sum_zero {c u : LeanVM.Parameters.E} : c + u = 0 ↔ ∀ q < 3, limbW c q = limbW u q := by
  rw [eq_zero_iff]
  refine forall_congr' fun q => imp_congr_right fun _ => ?_
  rw [limbW_add]
  constructor
  · intro h
    have := congrArg (· ^^^ limbW u q) h
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using this
  · intro h
    rw [h, Nat.xor_self]

/-- **A limb of the sum not zero** (2128 to 2087): entry `e` the sum. -/
theorem e2128_2087 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2128 (BaseB rt S σ0 m0 a c2128 Q2128) g st)
    {lf : Leaf} (hok : leafOk c2128 l2128_2087 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2128.envAt k g st.data) k st')
    (hne : ∃ q < 3, (c2128.envAt k g st.data).load 7 (24 + 8 * q) 8 ≠ g (coefG q)) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2087 (BaseB rt S σ0 m0 a c2087 Q2087)
      (gOf (sigmaOf c2128 c2087 lf.S) (c2128.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2087.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, rfl, hC, ⟨c0, c1, c2⟩, h36, h32, h40, h31, he,
    -, -, hD, hdts, hlo⟩ := sum_written h hS hA hq hs' hreg hl.1 (leafOk_edge_ws hok) hw hlim
  have hnz : ¬((dts bs j t)[e].2 + (uT bs j t).2 = 0) := fun hz => by
    obtain ⟨q, hq3, hq⟩ := hne
    refine hq ?_
    rw [hlo q hq3, (sum_zero.mp hz) q hq3]
    interval_cases q
    · exact c0.symm
    · exact c1.symm
    · exact c2.symm
  rw [ite_eq_right hnz] at hdts
  set g' := gOf (sigmaOf c2128 c2087 lf.S) (c2128.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ deltaCG ++ [1034, 1035, 1036], g' q = g q := keepG hσ _ (by decide)
  have gv : ∀ q, g' q = (sv [(31, .var 40), (32, .var 31), (33, .var 32)] q).eval (c2128.envAt k g st.data) :=
    fun q => by rw [hg', gOf_sv hσ]
  have hsz : (dts bs j (t + 1)).size = (dts bs j t).size := by rw [hdts, Array.size_setIfInBounds]
  exact ⟨(reg0 (L := Ld ++ Lf ++ L1) hrs).1, (reg0 (L := Ld ++ Lf ++ L1) hrs).2, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, rfl,
    hC.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (fun x hx => (hs'.2.2.1.2 x (by simp [hx])).2.1.2.1)
      (fun _ _ => rfl) fun _ _ => rfl,
    ⟨by rw [hkp 1035 (by simp), hkp 1034 (by simp), hdts]; exact hD, by rw [hkp 1036 (by simp), hsz]; exact h36⟩,
    by rw [gv 31, hkp 1035 (by simp)]; exact h40, by rw [gv 32, hkp 1036 (by simp)]; exact h31.trans h36.symm,
    by rw [gv 33]; exact h32⟩

omit [Host] in
/-- `ofNat n - 1`. -/
theorem sub1_eval [Kraken.Labels] {env : Env} {x : Sym} {n : Nat} (hx : x.eval env = BitVec.ofNat 64 n) (hn : 1 ≤ n) :
    (Sym.bin .sub .W64 x (.lit 1)).eval env = BitVec.ofNat 64 (n - 1) := by
  show BinOp.apply .sub .W64 (x.eval env) (BitVec.ofNat 64 1) = _
  rw [sub_eq, hx, sub1 hn]

/-- **Entry `e`'s sum zero** (2128 to 2151): `swap_remove(e)`, the last entry at region 7. -/
theorem e2128_2151 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2128 (BaseB rt S σ0 m0 a c2128 Q2128) g st)
    {lf : Leaf} (hok : leafOk c2128 l2128_2151 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2128.envAt k g st.data) k st')
    (hall : ∀ q < 3, (c2128.envAt k g st.data).load 7 (24 + 8 * q) 8 = g (coefG q)) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2151 (BaseB rt S σ0 m0 a c2151 Q2151)
      (gOf (sigmaOf c2128 c2151 lf.S) (c2128.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2151.rs = rsF ++ [(124, 48)] := rfl
  refine edge_step h hS hA rfl rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, rfl, hC, ⟨c0, c1, c2⟩, h36, h32, h40, h31, he,
    h41, -, hD, hdts, hlo⟩ := sum_written h hS hA hq hs' hreg hl.1 (leafOk_edge_ws hok) hw hlim
  have hz : (dts bs j t)[e].2 + (uT bs j t).2 = 0 := sum_zero.mpr fun q hq3 => by
    have := (hlo q hq3).symm.trans (hall q hq3)
    interval_cases q
    · exact ofNat_inj (limbW_lt _ 0) (limbW_lt _ 0) (this.trans c0)
    · exact ofNat_inj (limbW_lt _ 1) (limbW_lt _ 1) (this.trans c1)
    · exact ofNat_inj (limbW_lt _ 2) (limbW_lt _ 2) (this.trans c2)
  rw [ite_eq_left hz] at hdts
  set ts := (dts bs j t).setIfInBounds e ((uT bs j t).1, (dts bs j t)[e].2 + (uT bs j t).2) with hts
  have hsz : ts.size = (dts bs j t).size := Array.size_setIfInBounds
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  set g' := gOf (sigmaOf c2128 c2151 lf.S) (c2128.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ deltaCG ++ [1034, 1035, 1036], g' q = g q := keepG hσ _ (by decide)
  have gv : ∀ q, g' q = (sv [(43, .bin .add .W64 (.var 40) (.var 41)),
      (42, nbytes3 (.bin .sub .W64 (.var 31) (.lit 1))), (31, .bin .sub .W64 (.var 31) (.lit 1)),
      (124, .bin .add .W64 (.var 40) (nbytes3 (.bin .sub .W64 (.var 31) (.lit 1))))] q).eval
      (c2128.envAt k g st.data) := fun q => by rw [hg', gOf_sv hσ]
  have hn1 : 1 ≤ ts.size := by omega
  have hcap : ts.size - 1 < (g 1034).toNat := by have := hD.1; omega
  have h48 : 48 * (ts.size - 1) < 2 ^ 64 := by have := hD.2.1; omega
  have hsub : (Sym.bin .sub .W64 (.var 31) (.lit 1)).eval (c2128.envAt k g st.data) =
      BitVec.ofNat 64 (ts.size - 1) := sub1_eval (x := .var 31) (by rw [hsz]; exact h31) hn1
  have g42 : g' 42 = BitVec.ofNat 64 (48 * (ts.size - 1)) := by rw [gv 42]; exact nbytes3_eval hsub h48
  have g124 : g' 124 = g' 40 + g' 42 := by
    rw [gv 124, gv 40, gv 42]
    exact add_eq _ _
  have g40 : g' 40 = g 1035 := by rw [gv 40]; exact h40
  have g124' : g' 124 = off (g' 1035) (48 * (ts.size - 1)) := by rw [g124, g40, g42, hkp 1035 (by simp)]
  have hent := hD.entry (fun x hx => hnw x (by simp [hx])) hcap
  rw [← hkp 1035 (by simp), ← g124'] at hent
  have hin : InL (Ld ++ Lf ++ L1) (g' 124) 48 := by
    obtain ⟨x, hx, h1, h2⟩ := hent
    exact ⟨x, by simp [hx], h1, h2⟩
  exact ⟨(reg1 hrs hin).1, (reg1 hrs hin).2, alias_add hrs rfl g124, (fun _ hq => by cases hq),
    w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, ts, rfl,
    hC.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (fun x hx => hnw x (by simp [hx])) (fun _ _ => rfl)
      fun _ _ => rfl,
    by rw [hkp 1035 (by simp), hkp 1034 (by simp)]; exact hD, hsz, hdts, by rw [gv 32]; exact h32,
    g40.trans (hkp 1035 (by simp)).symm, by rw [hsz]; exact he, hsub ▸ gv 31, g42,
    by rw [gv 43, hkp 1035 (by simp)]; show BinOp.apply .add .W64 (g 40) (g 41) = _; rw [add_eq, h40, h41],
    g124'⟩

omit [Host] in
/-- A range in a block of `L`, not wrapping. -/
theorem InL.nowrap {L : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} (h : InL L b n)
    (hnw : ∀ x ∈ L, NoWrap x.1 x.2) : NoWrap b n := by
  obtain ⟨x, hx, h1, h2⟩ := h
  have := hnw x hx
  unfold NoWrap at this ⊢
  omega

/-- **The last entry read** (2151 to 2153): its words in MM0 and MM1. -/
theorem e2151_2153 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2151 (BaseB rt S σ0 m0 a c2151 Q2151) g st)
    {lf : Leaf} (hok : leafOk c2151 l2151_2153 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2151.envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2153 (BaseB rt S σ0 m0 a c2153 Q2153)
      (gOf (sigmaOf c2151 c2153 lf.S) (c2151.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c2151.rs = rsF ++ [(124, 48)] := rfl
  have hrs : c2153.rs = rsF ++ [(125, 48)] := rfl
  refine edge_step h hS hA hrsA rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, ts, hL, hC, hD, hsz, hdts, h32, h40, he, h31,
    -, h43, h124⟩ := hq
  subst hL
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  set g' := gOf (sigmaOf c2151 c2153 lf.S) (c2151.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ deltaCG ++ [1034, 1035, 1036], g' q = g q := keepG hσ _ (by decide)
  have gv : ∀ q, g' q = (sv [(125, .var 43), (31, .var 40), (32, .var 31), (33, .var 32), (50, .load 7 0 8),
      (51, .load 7 8 8), (52, .load 7 16 8), (53, .load 7 24 8), (54, .load 7 16 8), (55, .load 7 24 8),
      (56, .load 7 32 8), (57, .load 7 40 8)] q).eval (c2151.envAt k g st.data) := fun q => by rw [hg', gOf_sv hσ]
  have hlg : ∀ q < 6, g' (lastG q) = (c2151.envAt k g st.data).load 7 (8 * q) 8 := fun q hq => by
    interval_cases q <;> exact gv _
  have hDs := hD.1
  have hcap : ts.size - 1 < (g 1034).toNat := by omega
  have hcapE : e < (g 1034).toNat := by omega
  have hlastL : InL (Ld ++ Lf ++ L1) (off (g 1035) (48 * (ts.size - 1))) 48 := by
    obtain ⟨x, hx, h1, h2⟩ := hD.entry (fun x hx => hnw x (by simp [hx])) hcap
    exact ⟨x, by simp [hx], h1, h2⟩
  have hb7 : (c2151.envAt k g st.data).base 7 = off (g 1035) (48 * (ts.size - 1)) := by
    rw [Env.base_eq (region7 hrsA g), h124]
  have hbyte : ∀ o < 48, st'.data.dmem.get? (off (g 1035) (48 * (ts.size - 1)) + BitVec.ofNat 64 o) =
      some (Sym.byteOf (g' (lastG (o / 8))) (o % 8)) := fun o ho => by
    have hq : InBlk (Ld ++ Lf ++ L1) (off (g 1035) (48 * (ts.size - 1)) + BitVec.ofNat 64 o) :=
      hlastL.byte (hlastL.nowrap hnw) ho
    obtain ⟨-, -, hsome⟩ := blk_byte hs'.2.2.1 hq
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
    rw [hlg (o / 8) (by omega), byteOf_load (by omega) le_rfl, hb7, show 8 * (o / 8) + o % 8 = o by omega]
    show _ = some ((st.data.dmem.get? _).getD 0)
    rw [← hk _ hq, hy]
    rfl
  have g125 : g' 125 = off (g' 1035) (48 * e) := by rw [gv 125, hkp 1035 (by simp)]; exact h43
  have hent := hD.entry (fun x hx => hnw x (by simp [hx])) hcapE
  rw [← hkp 1035 (by simp), ← g125] at hent
  have hin : InL (Ld ++ Lf ++ L1) (g' 125) 48 := by
    obtain ⟨x, hx, h1, h2⟩ := hent
    exact ⟨x, by simp [hx], h1, h2⟩
  have hD' := hD.keep (fun x hx => hnw x (by simp [hx])) fun q hq => hk q (inBlk3 (.inl hq))
  exact ⟨(reg1 hrs hin).1, (reg1 hrs hin).2, (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, ts, rfl,
    hC.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (fun x hx => hnw x (by simp [hx]))
      (fun q hq => hk q (inBlk3 (.inr (.inr hq)))) (fun q hq => hk q (inBlk3 (.inr (.inl hq)))),
    by rw [hkp 1035 (by simp), hkp 1034 (by simp)]; exact hD', hsz, hdts, by rw [gv 33]; exact h32,
    by rw [gv 31, hkp 1035 (by simp)]; exact h40, he, by rw [gv 32]; exact h31, g125,
    by rw [hkp 1035 (by simp)]; exact hbyte⟩

/-- **The last entry over entry `e`** (2153 to 2085): the delta's terms `dts bs j (t + 1)`, `swap_remove(e)`. -/
theorem e2153_2085 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2153 (BaseB rt S σ0 m0 a c2153 Q2153) g st)
    {lf : Leaf} (hok : leafOk c2153 l2153_2085 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2153.envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2085 (BaseB rt S σ0 m0 a c2085 Q2085)
      (gOf (sigmaOf c2153 c2085 lf.S) (c2153.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hws := leafOk_edge_ws hok
  have hrsA : c2153.rs = rsF ++ [(125, 48)] := rfl
  have hrs : c2085.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, ts, hL, hC, hD, hsz, hdts, h33, h31, he, h32,
    h125, hbyte⟩ := hq
  subst hL
  have hB := hs'.2.2.1
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
  have hcapE : e < (g 1034).toNat := by have := hD.1; omega
  have hb7 : (c2153.regions g)[7]? = some (off (g 1035) (48 * e), 48) := by rw [region7 hrsA, h125]
  have h7 : (limOf lf.S).all (fun r => r.1 == 0 || (r.1 == 7 && decide (r.2.2 ≤ 48))) = true := by
    rw [show limOf lf.S = lf.S.mem.map (fun w => (w.r, w.off, w.off + w.n)) from rfl, hws]
    decide
  have hkept := fun q hq hout => kept_slot h hS hA hreg hB hl.1 hw hlim h7 hb7 (q := q) hq hout
  obtain ⟨hout1, hout2⟩ := out_slot hD hB.1 hnw hcapE
  have hf : ∀ o < 48, findWrite 7 o lf.S.mem = some (.var (lastG (o / 8)), o % 8) := by rw [hws]; decide
  have hmv : Moved st.data.dmem (off (g 1035) (48 * (ts.size - 1))) st'.data.dmem (off (g 1035) (48 * e)) 48 :=
    fun o ho => by
      rw [hl.1.mem 7 _ 48 hb7 o ho]
      unfold memByte
      rw [hf o ho, hbyte o ho]
      rfl
  have hlast : TermAt st'.data.dmem (off (g 1035) (48 * e)) (ts.getD (ts.size - 1) default) := by
    rw [← getElem_eq_getD (by omega)]
    exact term_move (hD.2.2.2 _ (by omega)) hmv
  have hD' := hD.swap he hlast fun e' he' hne o ho => by
    have hle : e' < (g 1034).toNat := by have := hD.1; omega
    refine hkept _ (inBlk3 (.inl ((hD.entry (fun x hx => hnw x (by simp [hx])) hle).byte ?_ ho)))
      (hout2 e' hle hne o ho)
    exact InL.nowrap (hD.entry (fun x hx => hnw x (by simp [hx])) hle) fun x hx => hnw x (by simp [hx])
  have hg' : gOf (sigmaOf c2153 c2085 lf.S) (c2153.envAt k g st.data) = g := by
    funext q
    rw [gOf_sv hσ]
    rfl
  rw [hg']
  exact ⟨(reg0 (L := Ld ++ Lf ++ L1) hrs).1, (reg0 (L := Ld ++ Lf ++ L1) hrs).2, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, rfl,
    hC.keep (fun _ _ => rfl) (fun x hx => hnw x (by simp [hx]))
      (fun q hq => hkept q (inBlk3 (.inr (.inr hq))) (hout1 q (.inr hq)))
      (fun q hq => hkept q (inBlk3 (.inr (.inl hq))) (hout1 q (.inl hq))),
    by rw [hdts]; exact hD', h31, by rw [h32, hdts, swapRemove_size], h33⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
