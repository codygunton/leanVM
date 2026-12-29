module

public import ProverAsm.Bus.X64.Sort.SmallE.Exits

/-!
# `small_sort_general<(usize, F192)>`: the left half's insertion

`la_step`, `lb_step`, `lz_step` (the hole's leaves `fillE`, `moveE`): from the head of step `i` (`la`), the inner loop
(`lb`) and the hole at `0` (`lz`):
`v[i]` stays when it is not below the scratch's `[i - 1]`, else `tmp = v[i]` goes to the ghosts `37` to `40` and the
hole moves left until the element before it is not above `tmp`, which then fills it (`Model.Sort.holeAt`). After the
last element, the right half's head or, when it is presorted, the merge.
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.SmallP
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-- A key the code reads, as a number. -/
theorem kb_eq (L : List TE) (j : Nat) : kb ueKey L j = BitVec.ofNat 64 (L.getD j default).1 := rfl

theorem ofNat0 (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

/-- `x - 32 + 32`. -/
theorem sub32_add (x : BitVec 64) : x + BitVec.ofNat 64 (2 ^ 64 - 32) + BitVec.ofNat 64 32 = x := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 (2 ^ 64 - 32) + BitVec.ofNat 64 32 = 0#64 by decide, BitVec.add_zero]

/-! ## The code's tests -/

section
variable [Kraken.Labels] {E : Env}

/-- `i + 1 = h`. -/
theorem c_end {i n : Nat} (h32 : E.vars 32 = BitVec.ofNat 64 i) (h4 : E.vars 4 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hi : i < 2 ^ 63) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 32) (.lit 1)) (.bin .shr .W64 (.var 4) (.lit 1))).eval E =
      decide (i + 1 = n / 2) :=
  ev_eqN (by rw [ev_add, ev_var, ev_lit, h32, ofNat_add1]) (ev_hS h4 hn) (by omega) (by omega)

/-- `i + 1 = n - h`. -/
theorem c_endR {i n : Nat} (h32 : E.vars 32 = BitVec.ofNat 64 i) (h4 : E.vars 4 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hi : i < 2 ^ 63) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 32) (.lit 1))
      (.bin .sub .W64 (.var 4) (.bin .shr .W64 (.var 4) (.lit 1)))).eval E =
      decide (i + 1 = n - n / 2) :=
  ev_eqN (by rw [ev_add, ev_var, ev_lit, h32, ofNat_add1]) (ev_nh h4 hn) (by omega) (by omega)

/-- The right half presorted: `n - h ≤ p0`. -/
theorem c_pre {p0 n : Nat} (h31 : E.vars 31 = BitVec.ofNat 64 p0) (h4 : E.vars 4 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hp : p0 < 2 ^ 64) :
    (SBool.not (.cmp .ult .W64 (.var 31) (.bin .sub .W64 (.var 4) (.bin .shr .W64 (.var 4) (.lit 1))))).eval E =
      decide (n - n / 2 ≤ p0) := by
  rw [ev_not, ev_ultN (a := .var 31) (b := .bin .sub .W64 (.var 4) (.bin .shr .W64 (.var 4) (.lit 1)))
    (by rw [ev_var, h31]) (ev_nh h4 hn) hp (by omega)]
  by_cases h : p0 < n - n / 2
  · simp [h]; omega
  · simp [h]; omega

/-- `i = 1`, by `32 i` (ghost 33). -/
theorem c_one {i : Nat} (h33 : E.vars 33 = BitVec.ofNat 64 (32 * i)) (hi : i < 2 ^ 32) :
    (SBool.cmp .eq .W64 (.var 33) (.lit 32)).eval E = decide (i = 1) := by
  rw [ev_eqN (x := 32 * i) (y := 32) (by rw [ev_var, h33]) rfl (by omega) (by decide)]
  exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

/-- The hole at `1`: `32 (p - 1) = 32`. -/
theorem c_p2 {p : Nat} (h36 : E.vars 36 = BitVec.ofNat 64 (32 * p)) (hp : 1 ≤ p) (hp' : p < 2 ^ 32) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 36) (.lit 18446744073709551584)) (.lit 32)).eval E =
      decide (p = 2) := by
  rw [ev_eqN (x := 32 * (p - 1)) (y := 32) (by rw [ev_add, ev_var, ev_lit, h36]; exact ofNat_pred hp) rfl
    (by omega) (by decide)]
  exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

/-- `tmp` below the element before the hole. -/
theorem c_below {a b : Nat} (h37 : E.vars 37 = BitVec.ofNat 64 a) (h2 : E.load 2 0 8 = BitVec.ofNat 64 b)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.var 37) (.load 2 0 8)).eval E = decide (a < b) :=
  ev_ultN (by rw [ev_var, h37]) (by rw [ev_load, h2]) ha hb

/-- `v[i]` not below the element before it. -/
theorem c_key {a b : Nat} (h2 : E.load 2 0 8 = BitVec.ofNat 64 a) (h3 : E.load 3 0 8 = BitVec.ofNat 64 b)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.not (.cmp .ult .W64 (.load 2 0 8) (.load 3 0 8))).eval E = !decide (a < b) := by
  rw [ev_not, ev_ultN (by rw [ev_load, h2]) (by rw [ev_load, h3]) ha hb]

end

/-! ## The scratch -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List TE} {m0 : MachineData}

/-- **A scratch element a leaf appends** at slot `M.length` from `o`, its other writes apart from `M`. -/
theorem sc_snoc (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) [Kraken.Labels] {E : Env}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) {rest : List (Nat × Nat × Nat)} {o : Nat}
    {M : List TE} (hM : 64 + 32 * (o + M.length) ≤ 1608)
    (hr : ∀ q ∈ rest, ∃ o' n, E.regions[q.1]? = some (lc m0 + BitVec.ofNat 64 o', n) ∧ o' + q.2.2 ≤ 1608 ∧
      (64 + 32 * (o + M.length) ≤ o' + q.2.1 ∨ o' + q.2.2 ≤ 64 + 32 * o))
    {d d' : DataMem} (hso : SameOutside d d' (InLim E (frD ++ rest))) (hv : ElemsAt UsizeEAt 32 d (el (sp m0) o) M)
    {x : TE} (hx : UsizeEAt d' (el (sp m0) (o + M.length)) x) : ElemsAt UsizeEAt 32 d' (el (sp m0) o) (M ++ [x]) :=
  eat_append (sc_keep hpre hSt h0 hM hr hso hv) (eat_single (by rw [el_add]; exact hx))

/-- **A scratch element a leaf stores at slot `j`** of `M` from `o`, its other writes apart from `M`'s other slots. -/
theorem sc_set (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) [Kraken.Labels] {E : Env}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) {rest : List (Nat × Nat × Nat)} {o j : Nat}
    {M : List TE} (hM : 64 + 32 * (o + M.length) ≤ 1608)
    (hr : ∀ q ∈ rest, ∃ o' n, E.regions[q.1]? = some (lc m0 + BitVec.ofNat 64 o', n) ∧ o' + q.2.2 ≤ 1608 ∧
      ((64 + 32 * (o + j) ≤ o' + q.2.1 ∧ o' + q.2.2 ≤ 64 + 32 * (o + j) + 32) ∨
        64 + 32 * (o + M.length) ≤ o' + q.2.1 ∨ o' + q.2.2 ≤ 64 + 32 * o))
    {d d' : DataMem} (hso : SameOutside d d' (InLim E (frD ++ rest))) (hv : ElemsAt UsizeEAt 32 d (el (sp m0) o) M)
    {x : TE} (hx : UsizeEAt d' (el (sp m0) (o + j)) x) : ElemsAt UsizeEAt 32 d' (el (sp m0) o) (M.set j x) :=
  ElemsAt.set usizeEAt_local hv (by rw [off, el_add]; exact hx) fun t ht hout => by
    rw [el_sp, addr_add]
    refine hso _ (lc_keep hpre hSt h0 (by omega) fun q hq => ?_)
    obtain ⟨o', n, hb, ho, hd⟩ := hr q hq
    exact ⟨o', n, hb, ho, by omega⟩

/-- The locals' region of an insertion cut. -/
theorem loc1 {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (h1 : A.rs[1]? = some (18, 64)) (g18 : g 18 = lc m0) :
    (A.envAt k g d).regions[1]? = some (lc m0 + BitVec.ofNat 64 0, 64) := by
  have h : (A.envAt k g d).regions[1]? = (A.rs[1]?).map fun (p : Nat × Nat) => (g p.1, p.2) :=
    Cut.regions_get A.toCut g 1
  rw [h, h1, Option.map_some, g18, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

end

/-! ## The exits after a step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List TE} {m0 : MachineData}

/-- **The left half sorted, the right half presorted: to the merge.** -/
theorem outL_mg (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + mg.i))
    (hok : edgeOk2 (σMg Sy) A mg 1 Sy (frD ++ rest) = true) (hr : toMg Sy scH (subL scH 32) = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a)
    (g18 : g 18 = lc m0) {i p0 : Nat} {L R : List TE} (hD : LeftDone rt σ xs m0 i p0 L R st'.data)
    (hend : i + 1 = hl xs) (hpr : xs.length - hl xs ≤ p0) {n : Nat} (hn : 1 < rank n) :
    Next k S rt σ xs m0 n g st.data st' := by
  have hlb := len_bound hpre
  have hh : hl xs = xs.length / 2 := rfl
  have h0 := env0 hA hA0 (d := st.data)
  have hr4 : (A.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := (fixed45 hpre hA).1
  obtain ⟨hLp, hLs, hLsc⟩ := hD.sorted hpre hend
  obtain ⟨hRp, hRs, hRt⟩ := ins_over hD.insR (by rw [srcR_length]; omega)
  have hscR' := hD.scR
  rw [hRt] at hscR'
  obtain ⟨g', hA'⟩ := to_mg hpre hSt hA hA0 hdA hm hpc hok hr hrest g18 (ev_scH h0 hr4 (by omega))
    (by rw [ev_subL, ev_scH h0 hr4 (by omega), sub32_add]) (by have := hD.hi; omega) hD.base hD.v hLp hLs hRp hRs
    hLsc hscR'
  exact Next.to 10 hA' (μ_rank (n' := 10) (n := n) hn _ _ _ _)

/-- **The left half sorted: to the right half's head.** -/
theorem outL_ra (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + ra.i))
    (hok : edgeOk2 (σRa Sy) A ra 1 Sy (frD ++ rest) = true)
    (hr : toRa Sy (.var 31) (.bin .shl .W32 (.un .trunc .W32 (.var 31)) (.lit 5)) vH scH = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a)
    (g18 : g 18 = lc m0) {i p0 : Nat} {L R : List TE} (g31 : g 31 = BitVec.ofNat 64 p0)
    (hD : LeftDone rt σ xs m0 i p0 L R st'.data) (hend : i + 1 = hl xs) (hpr : p0 < xs.length - hl xs) {n : Nat}
    (hn : 3 < rank n) : Next k S rt σ xs m0 n g st.data st' := by
  have hp01 : p0 = 1 ∨ p0 = 4 := by have := hD.hp0; unfold P0 at this; omega
  obtain ⟨g', hA'⟩ := left_to_ra hpre hSt hA hA0 hdA hm hpc hok hr hrest g18 g31 (ev_p32 g31 hp01) hD hend hpr
  exact Next.to 7 hA' (μ_rank (n' := 7) (n := n) hn _ _ _ _)

/-- **To the left half's next element.** -/
theorem outL_la (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + la.i))
    (hok : edgeOk2 (σLa Sy) A la 1 Sy (frD ++ rest) = true)
    (hr : toLa Sy (.var 31) (addL (.var 32) 1) (addF 32 (.var 33)) = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a)
    (g18 : g 18 = lc m0) {i p0 : Nat} {L R : List TE} (g31 : g 31 = BitVec.ofNat 64 p0)
    (g32 : g 32 = BitVec.ofNat 64 i) (g33 : g 33 = BitVec.ofNat 64 (32 * i))
    (hD : LeftDone rt σ xs m0 i p0 L R st'.data) (hnx : i + 1 < hl xs) {n : Nat} (hn : rank n = 5)
    (hin : (64 - i) * 2048 ≤ inner n g) : Next k S rt σ xs m0 n g st.data st' := by
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨g', hA', h32'⟩ := left_to_la hpre hSt hA hA0 hdA hm hpc hok hr hrest g18 g31
    (by rw [ev_addL, ev_var, Coarsen.envAt_vars, g32, ofNat_add1])
    (by rw [ev_addF, ev_var, Coarsen.envAt_vars, g33, ofNat_32add]) hD hnx
  refine Next.to 4 hA' (μ_inner (n := n) (n' := 4) (hn.symm ▸ rfl) ?_ _ _)
  show (64 - min 64 (g' 32).toNat) * 2048 + 2000 < inner n g
  rw [h32', toNat_small (show i + 1 < 2 ^ 64 by omega)]
  omega

end

/-! ## The head -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List TE} {m0 : MachineData}

/-- **From the left half's head of step `i`**: not below the scratch's `[i - 1]`, `v[i]` to `[i]` and the next
element, the right half's head or the merge; else `[i - 1]` to `[i]`, `tmp = v[i]`, and the hole at `i - 1`. -/
theorem la_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 la (PLa rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 4 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, ⟨i, L, hi1, hil, hI, hsc, g32, g33, g34, g35⟩, ⟨p0, R, hP0, hp0g, g31, hIR, hscR⟩⟩ :=
    hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  have hsl := srcL_length hpre
  rw [hsl] at hil
  obtain ⟨e4, e5⟩ := fixed45 hpre hA
  have hp0i : p0 ≤ i := by rw [g32, toNat_small (by omega)] at hp0g; exact hp0g
  have hp01 : p0 = 1 ∨ p0 = 4 := by unfold P0 at hP0; omega
  have g18 : g 18 = lc m0 := loc_ghost hA rfl (r := 1) rfl (by decide +kernel)
  let E := la.envAt k g st.data
  have h0 := env0 hA (A := la) rfl (d := st.data)
  obtain ⟨-, r2, r3⟩ := head_regs (k := k) (g' := g) (d := st.data) (B := la) rfl
  rw [g34, Nat.zero_add] at r2
  rw [g35, Nat.zero_add] at r3
  have r1 := loc1 (k := k) (A := la) (g := g) (d := st.data) rfl g18
  have hLl : L.length = hl xs := hI.1.trans hsl
  have hLi : (L.take i).length = i := by simp only [List.length_take, hLl]; omega
  have hRp : 64 + 32 * (hl xs + (R.take p0).length) ≤ 1608 := by
    have := List.length_take_le' p0 R
    rw [hIR.1, srcR_length] at this
    omega
  -- the keys: `v[i]`'s and the scratch's `[i - 1]`
  have hxi : xs.getD i default = L.getD i default := by
    rw [ins_get hI (by omega), srcL_get (by omega), Nat.zero_add]
  have k2 : E.load 2 0 8 = BitVec.ofNat 64 (L.getD i default).1 := by
    rw [load_key (K := ueKey) (xs := xs) (i := i) r2 hv (by omega) (by rw [Nat.add_zero, ofNat0]), kb_eq, hxi]
  have k3 : E.load 3 0 8 = BitVec.ofNat 64 (L.getD (i - 1) default).1 := by
    rw [load_key (K := ueKey) (xs := L.take i) r3 hsc (i := i - 1) (by omega)
      (by rw [Nat.add_zero, ofNat0, el_add, Nat.zero_add]), kb_eq, getD_take (by omega)]
  have hti : (L.getD i default).1 < 2 ^ 64 := by
    rw [← hxi]; exact kw_lt (K := ueKey) hv (by omega)
  have htp : (L.getD (i - 1) default).1 < 2 ^ 64 := by
    rw [← getD_take (n := i) (by omega)]; exact kw_lt (K := ueKey) hsc (by omega)
  have ck := c_key (E := E) k2 k3 hti htp
  have hr32 : E.vars 32 = BitVec.ofNat 64 i := g32
  have hr33 : E.vars 33 = BitVec.ofNat 64 (32 * i) := g33
  have hr31 : E.vars 31 = BitVec.ofNat 64 p0 := g31
  have hr4 : E.vars 4 = BitVec.ofNat 64 xs.length := e4
  -- the leaf's writes: the locals and the scratch's `[i]`
  have hrs : ∀ q ∈ [(1, 0, 64), (3, 32, 32 + 32)], ∃ o n, E.regions[q.1]? = some (lc m0 + BitVec.ofNat 64 o, n) ∧
      o + q.2.2 ≤ 1608 ∧ (64 + 32 * (0 + i) ≤ o + q.2.1 ∨ o + q.2.2 ≤ 64 + 32 * 0) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, 64, r1, by dsimp only; omega, .inr (by dsimp only; omega)⟩
    · exact ⟨64 + 32 * (i - 1), 64, by rw [r3, el_sp], by dsimp only; omega, .inl (by dsimp only; omega)⟩
  have hrsR : ∀ q ∈ [(1, 0, 64), (3, 32, 32 + 32)], ∃ o n, E.regions[q.1]? = some (lc m0 + BitVec.ofNat 64 o, n) ∧
      o + q.2.2 ≤ 1608 ∧ (64 + 32 * (hl xs + (R.take p0).length) ≤ o + q.2.1 ∨ o + q.2.2 ≤ 64 + 32 * hl xs) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, 64, r1, by dsimp only; omega, .inr (by dsimp only; omega)⟩
    · exact ⟨64 + 32 * (i - 1), 64, by rw [r3, el_sp], by dsimp only; omega, .inr (by dsimp only; omega)⟩
  have hrestL : ∀ a, InLim E [(1, 0, 64), (3, 0, 64)] a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a :=
    fun a h => .inl (rest_lc hpre hSt (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨0, 64, r1, by dsimp only; omega⟩
      · exact ⟨64 + 32 * (i - 1), 64, by rw [r3, el_sp], by dsimp only; omega⟩) a h)
  have leaf : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limI 3 32) = true →
      Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) xs ∧
        SameOutside st.data.dmem st'.data.dmem (InLim E (limI 3 32)) :=
    fun hm hw => let h := lc_leaf hpre hSt hA rfl hm (fun q hq => by
      obtain ⟨o, n, h, h', -⟩ := hrs q hq; exact ⟨o, n, h, h'⟩) hw hdf hinv hv
    ⟨h.1, h.2.1, h.2.2.1⟩
  have ea : el (sp m0) (i - 1) + BitVec.ofNat 64 32 = el (sp m0) (0 + (L.take i).length) := by
    rw [el_succ, hLi, Nat.zero_add, Nat.sub_add_cancel hi1]
  -- not below: `v[i]` to `[i]`, the next element, the right half's head, the merge
  have hx2 : UsizeEAt E.mem0 (E.base 2 + BitVec.ofNat 64 0) (L.getD i default) := by
    rw [Env.base_eq r2, ← hxi]; exact elem_at hv (by omega)
  have done : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limI 3 32) = true →
      cpE Sy 3 32 (ldW 2) = true → (L.getD (i - 1) default).1 ≤ (L.getD i default).1 →
      LeftDone rt σ xs m0 i p0 L R st'.data := by
    intro Sy st' hm hw hcp hle
    obtain ⟨hb, hv', hso⟩ := leaf hm hw
    have hput := put_at hm r3 hcp (by omega) (fun w _ => rfl) hx2
    rw [ea] at hput
    have hsc' := sc_snoc hpre hSt h0 (by rw [hLi]; omega) (by rw [hLi]; exact hrs) hso hsc hput
    rw [getD_eq (by omega), ← List.take_succ_eq_append_getElem (by omega)] at hsc'
    refine ⟨hb, hv', ?_, hsc', by omega, hP0, by omega, hIR, sc_keep hpre hSt h0 hRp hrsR hso hscR⟩
    have := ins_step (src := srcL xs) (h := i) (by omega) hI (Nat.le_refl i) (fun _ => hle) (fun r h1 h2 => by omega)
    rwa [holeAt_self (by omega)] at this
  -- below: `[i - 1]` to `[i]`, the hole at `i - 1`
  have hx3 : UsizeEAt E.mem0 (E.base 3 + BitVec.ofNat 64 0) (L.getD (i - 1) default) := by
    have := hsc (i - 1) (by omega)
    rw [List.getElem_take, ← getD_eq (by omega)] at this
    have e : off (el (sp m0) 0) (32 * (i - 1)) = el (sp m0) (i - 1) := by
      show el (sp m0) 0 + BitVec.ofNat 64 (32 * (i - 1)) = _; rw [el_add, Nat.zero_add]
    rw [Env.base_eq r3, ofNat0, ← e]
    exact this
  have hole : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limI 3 32) = true →
      cpE Sy 3 32 (ldW 3) = true → (L.getD i default).1 < (L.getD (i - 1) default).1 →
      LeftHole rt σ xs m0 i i p0 L R st'.data := by
    intro Sy st' hm hw hcp hlt
    obtain ⟨hb, hv', hso⟩ := leaf hm hw
    have hput := put_at hm r3 hcp (by omega) (fun w _ => rfl) hx3
    rw [ea] at hput
    have hsc' := sc_snoc hpre hSt h0 (by rw [hLi]; omega) (by rw [hLi]; exact hrs) hso hsc hput
    rw [← holeAt_first hi1 (by omega)] at hsc'
    exact ⟨hb, hv', hI, hi1, hil, hi1, Nat.le_refl i, hsc', fun r h1 h2 => by
      obtain rfl : r = i - 1 := by omega
      exact hlt, hP0, hp0i, hIR, sc_keep hpre hSt h0 hRp hrsR hso hscR⟩
  have hg32 : (g 32).toNat = i := by rw [g32, toNat_small (by omega)]
  have hw := wwLa
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨⟨w0, w1⟩, w2⟩, w3⟩ := hw
  -- the hole's ghosts: `tmp = v[i]` (region 2), by the leaf's registers
  obtain ⟨⟨b31, b32, b33, b36, b37, b35⟩, ⟨z31, z32, z33, z37, z35⟩⟩ := gLh (E := E) rLa3
  have e37 : (Sym.load 2 0 8).eval E = BitVec.ofNat 64 (L.getD i default).1 := k2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wLa
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last element, the right half presorted: the merge
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    have c3 := hc.2.2.1
    dsimp only at c3
    rw [c_pre hr31 hr4 (by omega) (by omega), decide_eq_true_eq] at c1
    rw [c_end hr32 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    rw [ck, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    have hD := done hm w0 cLa0 (by omega)
    exact .done _ (outL_mg hpre hSt hA rfl rfl hm hpc okLaMg rLa0 hrestL g18 hD (by omega) (by omega) (by decide))
  · -- the last element: the right half's head
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    have c3 := hc.2.2.1
    dsimp only at c3
    rw [c_pre hr31 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c1
    rw [c_end hr32 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    rw [ck, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    have hD := done hm w1 cLa1 (by omega)
    exact .done _ (outL_ra hpre hSt hA rfl rfl hm hpc okLaRa rLa1 hrestL g18 g31 hD (by omega) (by omega)
      (by decide))
  · -- the next element
    have c2 := hc.1
    dsimp only at c2
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_end hr32 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c2
    rw [ck, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    have hD := done hm w2 cLa2 (by omega)
    exact .done _ (outL_la hpre hSt hA rfl rfl hm hpc okLaLa rLa2 hrestL g18 g31 g32 g33 hD (by omega) rfl
      (by simp only [inner, hg32]; omega))
  · -- below, `i = 1`: the hole at `0`
    have c1 := hc.1
    dsimp only at c1
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_one hr33 (by omega), decide_eq_true_eq] at c1
    rw [ck, Bool.not_eq_false', decide_eq_true_eq] at c3
    have hH := hole hm w3 cLa3 c3
    subst c1
    have f37 : gOf (σLz wLa.S3 ++ σTmp 2) E 37 = BitVec.ofNat 64 (L.getD 1 default).1 := z37.trans e37
    have ftmp : TmpIs (gOf (σLz wLa.S3 ++ σTmp 2) E) (L.getD 1 default) := tmp_of (r := 2) (fun w hw => by
      rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
      · exact z37
      all_goals rfl) hx2
    have f35 : gOf (σLz wLa.S3 ++ σTmp 2) E 35 = el (sp m0) (0 + (1 - 2)) := z35.trans ((ev_sc h0).trans (el0 _).symm)
    have hA' := left_to_hole (B := lz) (P' := PLz rt σ xs m0) hpre hSt hA rfl rfl hm hpc okLaLz rfl rfl rfl rfl
      hrestL hH rfl g18 (z31.trans g31) (z32.trans g32) (z33.trans g33) f37 ftmp f35 (fun h => absurd rfl h)
      (by decide) (by omega)
      (al_lz (regs0 rfl ((show gOf (σLz wLa.S3 ++ σTmp 2) E 17 = g 17 from rfl).trans (base17 hA)))
        ((Env.base_eq (hole_regs (B := lz) rfl).1).trans g18)
        ((Env.base_eq (hole_regs (B := lz) rfl).2).trans (f35.trans (el0 _)))) fun _ h => h
    exact .done _ (Next.to 6 hA' (μ_inner (n := 4) (n' := 6) rfl
      (by
        show (64 - min 64 (gOf (σLz wLa.S3 ++ σTmp 2) E 32).toNat) * 2048 <
          (64 - min 64 (g 32).toNat) * 2048 + 2000
        have e1 : (gOf (σLz wLa.S3 ++ σTmp 2) E 32).toNat = (g 32).toNat :=
          congrArg BitVec.toNat (show gOf (σLz wLa.S3 ++ σTmp 2) E 32 = g 32 from z32)
        omega) _ _))
  · -- below: the hole at `i - 1`
    have c1 := hc.1
    dsimp only at c1
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_one hr33 (by omega), decide_eq_false_iff_not] at c1
    rw [ck, Bool.not_eq_false', decide_eq_true_eq] at c3
    have hH := hole hm w3 cLa3 c3
    have f37 : gOf (σLb wLa.S3 ++ σTmp 2) E 37 = BitVec.ofNat 64 (L.getD i default).1 := b37.trans e37
    have ftmp : TmpIs (gOf (σLb wLa.S3 ++ σTmp 2) E) (L.getD i default) := tmp_of (r := 2) (fun w hw => by
      rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
      · exact b37
      all_goals rfl) hx2
    have f35 : gOf (σLb wLa.S3 ++ σTmp 2) E 35 = el (sp m0) (0 + (i - 2)) := by
      refine b35.trans ?_
      rw [ev_addS, ev_spS h0, ev_var, hr33, lc_32' m0 (by omega), Nat.zero_add]
    have f36 : gOf (σLb wLa.S3 ++ σTmp 2) E 36 = BitVec.ofNat 64 (32 * i) := b36.trans hr33
    have hA' := left_to_hole (B := lb) (P' := PLb rt σ xs m0) (p := i) hpre hSt hA rfl rfl hm hpc okLaLb rfl rfl rfl rfl
      hrestL hH rfl g18 (b31.trans g31) (b32.trans g32) (b33.trans g33) f37 ftmp f35 (fun _ => f36)
      (by decide) (by omega)
      (al_lb (by omega) (regs0 rfl ((show gOf (σLb wLa.S3 ++ σTmp 2) E 17 = g 17 from rfl).trans (base17 hA))) f36
        ((Env.base_eq (hole_regs (B := lb) rfl).1).trans g18)
        ((Env.base_eq (hole_regs (B := lb) rfl).2).trans (f35.trans (by rw [Nat.zero_add]))))
      fun _ ⟨a, b, c, d⟩ => ⟨a, b, ⟨i, by omega, c⟩, d⟩
    exact .done _ (Next.to 5 hA' (μ_inner (n := 4) (n' := 5) rfl
      (by
        show (64 - min 64 (gOf (σLb wLa.S3 ++ σTmp 2) E 32).toNat) * 2048 +
            min 1999 (gOf (σLb wLa.S3 ++ σTmp 2) E 36).toNat < (64 - min 64 (g 32).toNat) * 2048 + 2000
        rw [show gOf (σLb wLa.S3 ++ σTmp 2) E 32 = g 32 from b32, hg32, f36,
          toNat_small (show 32 * i < 2 ^ 64 by omega)]
        omega) _ _))

end

/-! ## The hole's leaves -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List TE} {m0 : MachineData}

omit [Host] in
/-- An insertion leaf's ranges: the locals, `[lo, lo + 32)` of region 2 at the scratch's slot `o + t`; apart from
`len` slots from `oM` unless they hold slot `j`. -/
theorem ins_rest [Kraken.Labels] {E : Env} {o t n lo : Nat}
    (hr1 : E.regions[1]? = some (lc m0 + BitVec.ofNat 64 0, 64)) (hr2 : E.regions[2]? = some (el (sp m0) (o + t), n))
    (hn : 64 + 32 * (o + t) + n ≤ 1608) (hlo : lo + 32 ≤ n) {oM len j : Nat}
    (hap : (32 * (o + t) + lo = 32 * (oM + j)) ∨ 64 + 32 * (oM + len) ≤ 64 + 32 * (o + t) + lo ∨
      64 + 32 * (o + t) + lo + 32 ≤ 64 + 32 * oM) :
    ∀ q ∈ [(1, 0, 64), (2, lo, lo + 32)], ∃ o' n', E.regions[q.1]? = some (lc m0 + BitVec.ofNat 64 o', n') ∧
      o' + q.2.2 ≤ 1608 ∧ ((64 + 32 * (oM + j) ≤ o' + q.2.1 ∧ o' + q.2.2 ≤ 64 + 32 * (oM + j) + 32) ∨
        64 + 32 * (oM + len) ≤ o' + q.2.1 ∨ o' + q.2.2 ≤ 64 + 32 * oM) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨0, 64, hr1, by dsimp only; omega, .inr (.inr (by dsimp only; omega))⟩
  · exact ⟨64 + 32 * (o + t), n, by rw [hr2, el_sp], by dsimp only; omega, by dsimp only; omega⟩

/-- **`tmp` into the hole at `p - 1`** of a half's step `i`, the half from the scratch's slot `o`, region 2 at its slot
`o + t`, `tmp` at its byte `lo`: the step's list, its first `i + 1` sorted, in the scratch; the other half's `M` kept.
-/
theorem fillE (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} (hA : AtP k S xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr) (hm : Match (A.envAt k g st.data) Sy st'.data) {n lo o t i p : Nat} {src L : List TE}
    (hr1 : (A.envAt k g st.data).regions[1]? = some (lc m0 + BitVec.ofNat 64 0, 64))
    (hr2 : (A.envAt k g st.data).regions[2]? = some (el (sp m0) (o + t), n)) (hpos : 32 * t + lo = 32 * (p - 1))
    (hn : 64 + 32 * (o + t) + n ≤ 1608) (hlo : lo + 32 ≤ n) (hw : writesWithin Sy (limI 2 lo) = true)
    (hcp : cpE Sy 2 lo tmpG = true) (hdf : st.data.df = false) (hinv : rt.Inv σ st.data.dmem)
    (hv : EAt st.data (reg m0 .rdi) xs) (htmp : TmpIs g (L.getD i default)) (hI : InsE src L i)
    (hil : i < src.length) (hp1 : 1 ≤ p) (hpi : p ≤ i) (hM : 64 + 32 * (o + i + 1) ≤ 1608)
    (hsc : EAt st.data (el (sp m0) o) ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1)))
    (hlt : ∀ r, p - 1 ≤ r → r < i → (L.getD i default).1 < (L.getD r default).1)
    (hle : 1 < p → (L.getD (p - 2) default).1 ≤ (L.getD i default).1)
    {oM : Nat} {M : List TE} (hMb : 64 + 32 * (oM + M.length) ≤ 1608)
    (hap : 64 + 32 * (oM + M.length) ≤ 64 + 32 * (o + t) + lo ∨ 64 + 32 * (o + t) + lo + 32 ≤ 64 + 32 * oM)
    (hMv : EAt st.data (el (sp m0) oM) M) :
    Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) xs ∧ InsE src (holeAt L (p - 1) i (L.getD i default)) (i + 1) ∧
      EAt st'.data (el (sp m0) o) ((holeAt L (p - 1) i (L.getD i default)).take (i + 1)) ∧
      EAt st'.data (el (sp m0) oM) M := by
  have hLl : L.length = src.length := hI.1
  have h0 := env0 hA hA0 (d := st.data)
  have hHl := holeAt_take_length (y := L.getD (p - 1) default) (show p - 1 ≤ i by omega) (show i < L.length by omega)
  have hrM := ins_rest (m0 := m0) hr1 hr2 hn hlo (oM := oM) (len := M.length) (j := M.length) (.inr hap)
  have hrH := ins_rest (m0 := m0) hr1 hr2 hn hlo (oM := o) (len := i + 1) (j := p - 1) (.inl (by omega))
  obtain ⟨hb, hv', hso, -⟩ := lc_leaf hpre hSt hA hA0 hm (fun q hq => by
    obtain ⟨o', n', h, h', -⟩ := hrM q hq; exact ⟨o', n', h, h'⟩) hw hdf hinv hv
  have hput := tmp_put hm hr2 hcp hlo (g := g) (fun _ _ => rfl) htmp
  have ea : el (sp m0) (o + t) + BitVec.ofNat 64 lo = el (sp m0) (o + (p - 1)) := by
    show sp m0 + BitVec.ofNat 64 (32 * (o + t)) + BitVec.ofNat 64 lo = sp m0 + BitVec.ofNat 64 (32 * (o + (p - 1)))
    rw [addr_add]; congr 2; omega
  rw [ea] at hput
  have hsc' := sc_set hpre hSt h0 (o := o) (j := p - 1) (by rw [hHl]; omega)
    (by rw [hHl]; exact hrH) hso hsc hput
  rw [holeAt_take_set (by omega) (by omega)] at hsc'
  refine ⟨hb, hv', ins_step hil hI (by omega) (fun h => ?_) hlt, hsc',
    sc_keep hpre hSt h0 hMb (fun q hq => by
      obtain ⟨o', n', h, h', hd⟩ := hrM q hq
      exact ⟨o', n', h, h', by omega⟩) hso hMv⟩
  rw [show p - 1 - 1 = p - 2 by omega]
  exact hle (by omega)

/-- **The hole one place left** in a half's step `i`, the half from the scratch's slot `o`: the scratch's `[p - 2]`
to `[p - 1]`, `tmp` below it; the other half's `M` kept. -/
theorem moveE (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} (hA : AtP k S xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr) (hm : Match (A.envAt k g st.data) Sy st'.data) {o i p : Nat} {L : List TE}
    (hr1 : (A.envAt k g st.data).regions[1]? = some (lc m0 + BitVec.ofNat 64 0, 64))
    (hr2 : (A.envAt k g st.data).regions[2]? = some (el (sp m0) (o + (p - 2)), 64))
    (hw : writesWithin Sy (limI 2 32) = true) (hcp : cpE Sy 2 32 (ldW 2) = true) (hdf : st.data.df = false)
    (hinv : rt.Inv σ st.data.dmem) (hv : EAt st.data (reg m0 .rdi) xs) (hil : i < L.length)
    (hM : 64 + 32 * (o + i + 1) ≤ 1608) (hp2 : 2 ≤ p) (hpi : p ≤ i)
    (hsc : EAt st.data (el (sp m0) o) ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1)))
    (hlt : ∀ r, p - 1 ≤ r → r < i → (L.getD i default).1 < (L.getD r default).1)
    (hbelow : (L.getD i default).1 < (L.getD (p - 2) default).1)
    {oM : Nat} {M : List TE} (hMb : 64 + 32 * (oM + M.length) ≤ 1608)
    (hap : 64 + 32 * (oM + M.length) ≤ 64 + 32 * (o + (p - 2)) + 32 ∨ 64 + 32 * (o + (p - 2)) + 64 ≤ 64 + 32 * oM)
    (hMv : EAt st.data (el (sp m0) oM) M) :
    Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) xs ∧
      EAt st'.data (el (sp m0) o) ((holeAt L (p - 1 - 1) i (L.getD (p - 1 - 1) default)).take (i + 1)) ∧
      (∀ r, p - 1 - 1 ≤ r → r < i → (L.getD i default).1 < (L.getD r default).1) ∧
      EAt st'.data (el (sp m0) oM) M := by
  have h0 := env0 hA hA0 (d := st.data)
  have hHl := holeAt_take_length (y := L.getD (p - 1) default) (show p - 1 ≤ i by omega) hil
  have hrM := ins_rest (m0 := m0) (lo := 32) hr1 hr2 (by omega) (by omega) (oM := oM) (len := M.length)
    (j := M.length) (.inr hap)
  have hrH := ins_rest (m0 := m0) (lo := 32) hr1 hr2 (by omega) (by omega) (oM := o) (len := i + 1) (j := p - 1)
    (.inl (by omega))
  obtain ⟨hb, hv', hso, -⟩ := lc_leaf hpre hSt hA hA0 hm (fun q hq => by
    obtain ⟨o', n', h, h', -⟩ := hrM q hq; exact ⟨o', n', h, h'⟩) hw hdf hinv hv
  -- the scratch's `[p - 2]`: `L[p - 2]`
  have hx : UsizeEAt (A.envAt k g st.data).mem0 ((A.envAt k g st.data).base 2 + BitVec.ofNat 64 0)
      (L.getD (p - 2) default) := by
    have := hsc (p - 2) (by omega)
    rw [← getD_eq (by omega), holeAt_take_get (by omega) (by omega) hil] at this
    have e : off (el (sp m0) o) (32 * (p - 2)) = el (sp m0) (o + (p - 2)) := el_el _ _ _
    rw [e] at this
    rw [Env.base_eq hr2, ofNat0]
    exact this
  have hput := put_at hm hr2 hcp (by omega) (fun w _ => rfl) hx
  have ea : el (sp m0) (o + (p - 2)) + BitVec.ofNat 64 32 = el (sp m0) (o + (p - 1)) := by
    rw [el_succ]; congr 1; omega
  rw [ea] at hput
  have hsc' := sc_set hpre hSt h0 (o := o) (j := p - 1) (by rw [hHl]; omega) (by rw [hHl]; exact hrH) hso hsc hput
  rw [holeAt_take_set (by omega) hil, show p - 2 = p - 1 - 1 by omega, holeAt_shift (by omega) (by omega) hil] at hsc'
  refine ⟨hb, hv', hsc', fun r h1 h2 => ?_, sc_keep hpre hSt h0 hMb (fun q hq => by
      obtain ⟨o', n', h, h', hd⟩ := hrM q hq
      exact ⟨o', n', h, h', by omega⟩) hso hMv⟩
  rcases Nat.lt_or_ge r (p - 1) with h | h
  · obtain rfl : r = p - 1 - 1 := by omega
    rw [show p - 1 - 1 = p - 2 by omega]
    exact hbelow
  · exact hlt r h h2

/-- A hole cut's ranges past the frame: outer memory. -/
theorem hole_rest (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) [Kraken.Labels] {E : Env} {g : Nat → BitVec 64}
    {o n m : Nat} (hr1 : E.regions[1]? = some (lc m0 + BitVec.ofNat 64 0, 64))
    (hr2 : E.regions[2]? = some (el (sp m0) o, n)) (hn : 64 + 32 * o + m ≤ 1608) :
    ∀ a, InLim E [(1, 0, 64), (2, 0, m)] a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a :=
  fun a h => .inl (rest_lc hpre hSt (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, 64, hr1, by dsimp only; omega⟩
    · exact ⟨64 + 32 * o, n, by rw [hr2, el_sp], by dsimp only; omega⟩) a h)

/-- **From the left half's inner loop**, the hole at `p - 1 ≥ 1`: `tmp` below the scratch's `[p - 2]`, the hole one
place left (to `0`, `lz`); else `tmp` into it, and the next element, the right half's head or the merge. -/
theorem lb_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 lb (PLb rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 5 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, ⟨p, hp2, i, L, hi1, hil, hI, hp1, hpi, hsc, g32, g33, g37, gtmp, g35, g36, hlt⟩,
    ⟨p0, R, hP0, hp0g, g31, hIR, hscR⟩⟩ := hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  have hsl := srcL_length hpre
  rw [hsl] at hil
  obtain ⟨e4, -⟩ := fixed45 hpre hA
  have hp0i : p0 ≤ i := by rw [g32, toNat_small (by omega)] at hp0g; exact hp0g
  have hLl : L.length = hl xs := hI.1.trans hsl
  have g18 : g 18 = lc m0 := loc_ghost hA rfl (r := 1) rfl (by decide +kernel)
  let E := lb.envAt k g st.data
  have h0 := env0 hA (A := lb) rfl (d := st.data)
  have r1 := loc1 (k := k) (A := lb) (g := g) (d := st.data) rfl g18
  obtain ⟨-, r2⟩ := hole_regs (k := k) (g' := g) (d := st.data) (B := lb) rfl
  rw [g35] at r2
  have g36' := g36 (by omega)
  have hRl : 64 + 32 * (hl xs + (R.take p0).length) ≤ 1608 := by
    have := List.length_take_le' p0 R
    rw [hIR.1, srcR_length] at this
    omega
  have hti : (L.getD i default).1 < 2 ^ 64 := by
    rw [ins_get hI (by omega), srcL_get (by omega)]; exact kw_lt (K := ueKey) hv (by omega)
  have hHp : ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1)).getD (p - 2) default =
      L.getD (p - 2) default := holeAt_take_get (by omega) (by omega) (by omega)
  have hHl := holeAt_take_length (y := L.getD (p - 1) default) (show p - 1 ≤ i by omega) (show i < L.length by omega)
  have k2 : E.load 2 0 8 = BitVec.ofNat 64 (L.getD (p - 2) default).1 := by
    rw [load_key (K := ueKey) r2 hsc (i := p - 2) (by omega) (by rw [Nat.add_zero, ofNat0, el_add]), kb_eq, hHp]
  have htp : (L.getD (p - 2) default).1 < 2 ^ 64 := by
    rw [← hHp]; exact kw_lt (K := ueKey) hsc (by omega)
  have hr4 : E.vars 4 = BitVec.ofNat 64 xs.length := e4
  have hr31 : E.vars 31 = BitVec.ofNat 64 p0 := g31
  have hr32 : E.vars 32 = BitVec.ofNat 64 i := g32
  have hr36 : E.vars 36 = BitVec.ofNat 64 (32 * p) := g36'
  have hr37 : E.vars 37 = BitVec.ofNat 64 (L.getD i default).1 := g37
  have ck := c_below hr37 k2 hti htp
  have hg32 : (g 32).toNat = i := by rw [g32, toNat_small (by omega)]
  have hg36 : (g 36).toNat = 32 * p := by rw [g36', toNat_small (by omega)]
  have hrestL := hole_rest (g := g) hpre hSt r1 r2 (m := 64) (by omega)
  have hw := wwLb
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨⟨w0, w1⟩, w2⟩, w3⟩ := hw
  have fill : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limI 2 32) = true →
      cpE Sy 2 32 tmpG = true → (L.getD (p - 2) default).1 ≤ (L.getD i default).1 →
      LeftDone rt σ xs m0 i p0 (holeAt L (p - 1) i (L.getD i default)) R st'.data := by
    intro Sy st' hm hw hcp hle
    obtain ⟨hb, hv', hI', hsc', hR'⟩ := fillE hpre hSt hA rfl hm (o := 0) (t := p - 2) (lo := 32) r1 r2 (by omega)
      (by omega) (by omega) hw hcp hdf hinv hv gtmp hI (by omega) hp1 hpi (by omega) hsc hlt (fun _ => hle) hRl
      (.inr (by omega)) hscR
    exact ⟨hb, hv', hI', hsc', by omega, hP0, by omega, hIR, hR'⟩
  have move : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limI 2 32) = true →
      cpE Sy 2 32 (ldW 2) = true → (L.getD i default).1 < (L.getD (p - 2) default).1 →
      LeftHole rt σ xs m0 i (p - 1) p0 L R st'.data := by
    intro Sy st' hm hw hcp hbl
    obtain ⟨hb, hv', hsc', hlt', hR'⟩ := moveE hpre hSt hA rfl hm (o := 0) r1 r2 hw hcp hdf hinv hv (by omega)
      (by omega) hp2 hpi hsc hlt hbl hRl (.inr (by omega)) hscR
    exact ⟨hb, hv', hI, hi1, by omega, by omega, by omega, hsc', hlt', hP0, hp0i, hIR, hR'⟩
  have hin : (64 - i) * 2048 ≤ inner 5 g := by
    show _ ≤ (64 - min 64 (g 32).toNat) * 2048 + min 1999 (g 36).toNat
    rw [hg32]; omega
  obtain ⟨⟨b31, b32, b33, b36, b37, b35⟩, ⟨z31, z32, z33, z37, z35⟩⟩ := gLh (E := E) rLb0
  have hsub : (subL (.var 36) 32).eval E = BitVec.ofNat 64 (32 * (p - 1)) := by
    rw [ev_subL, ev_var, hr36, ofNat_pred (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wLb
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below, the hole at `1`: to `0`
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_p2 hr36 (by omega) (by omega), decide_eq_true_eq] at c1
    rw [ck, decide_eq_true_eq] at c2
    have hH := move hm w0 cLb0 c2
    subst c1
    have ftmp : TmpIs (gOf (σLz wLb.S0) E) (L.getD i default) := TmpIs.congr (fun w hw => by
      rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
      · exact z37
      all_goals rfl) gtmp
    have f35 : gOf (σLz wLb.S0) E 35 = el (sp m0) (0 + (2 - 1 - 2)) := z35.trans ((ev_sc h0).trans (el0 _).symm)
    have hA' := left_to_hole (B := lz) (P' := PLz rt σ xs m0) hpre hSt hA rfl rfl hm hpc okLbLz rfl rfl rfl rfl
      hrestL hH rfl g18 (z31.trans g31) (z32.trans g32) (z33.trans g33) (z37.trans hr37) ftmp f35
      (fun h => absurd rfl h) (by decide) (by omega)
      (al_lz (regs0 rfl ((show gOf (σLz wLb.S0) E 17 = g 17 from rfl).trans (base17 hA)))
        ((Env.base_eq (hole_regs (B := lz) rfl).1).trans g18)
        ((Env.base_eq (hole_regs (B := lz) rfl).2).trans (f35.trans (el0 _)))) fun _ h => h
    exact .done _ (Next.to 6 hA' (μ_inner (n := 5) (n' := 6) rfl
      (by
        show (64 - min 64 (gOf (σLz wLb.S0) E 32).toNat) * 2048 <
          (64 - min 64 (g 32).toNat) * 2048 + min 1999 (g 36).toNat
        have e1 : (gOf (σLz wLb.S0) E 32).toNat = (g 32).toNat :=
          congrArg BitVec.toNat (show gOf (σLz wLb.S0) E 32 = g 32 from z32)
        omega) _ _))
  · -- below: the hole one place left
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_p2 hr36 (by omega) (by omega), decide_eq_false_iff_not] at c1
    rw [ck, decide_eq_true_eq] at c2
    have hH := move hm w0 cLb0 c2
    have ftmp : TmpIs (gOf (σLb wLb.S0) E) (L.getD i default) := TmpIs.congr (fun w hw => by
      rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
      · exact b37
      all_goals rfl) gtmp
    have f36 : gOf (σLb wLb.S0) E 36 = BitVec.ofNat 64 (32 * (p - 1)) := b36.trans hsub
    have f35 : gOf (σLb wLb.S0) E 35 = el (sp m0) (0 + (p - 1 - 2)) := by
      refine b35.trans ?_
      rw [ev_addS, ev_spS h0, hsub, lc_32' m0 (by omega), Nat.zero_add]
    have hA' := left_to_hole (B := lb) (P' := PLb rt σ xs m0) (p := p - 1) hpre hSt hA rfl rfl hm hpc okLbLb rfl rfl
      rfl rfl hrestL hH rfl g18 (b31.trans g31) (b32.trans g32) (b33.trans g33) (b37.trans hr37) ftmp f35
      (fun _ => f36) (by decide) (by omega)
      (al_lb (by omega) (regs0 rfl ((show gOf (σLb wLb.S0) E 17 = g 17 from rfl).trans (base17 hA))) f36
        ((Env.base_eq (hole_regs (B := lb) rfl).1).trans g18)
        ((Env.base_eq (hole_regs (B := lb) rfl).2).trans (f35.trans (by rw [Nat.zero_add]))))
      fun _ ⟨a, b, c, d⟩ => ⟨a, b, ⟨p - 1, by omega, c⟩, d⟩
    exact .done _ (Next.to 5 hA' (μ_inner (n := 5) (n' := 5) rfl
      (by
        show (64 - min 64 (gOf (σLb wLb.S0) E 32).toNat) * 2048 + min 1999 (gOf (σLb wLb.S0) E 36).toNat <
          (64 - min 64 (g 32).toNat) * 2048 + min 1999 (g 36).toNat
        have e1 : (gOf (σLb wLb.S0) E 32).toNat = (g 32).toNat :=
          congrArg BitVec.toNat (show gOf (σLb wLb.S0) E 32 = g 32 from b32)
        have e2 : (gOf (σLb wLb.S0) E 36).toNat = 32 * (p - 1) := by rw [f36, toNat_small (by omega)]
        omega) _ _))
  · -- not below, the last element, the right half presorted: the merge
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    have c3 := hc.2.2.1
    dsimp only at c3
    rw [c_pre hr31 hr4 (by omega) (by omega), decide_eq_true_eq] at c1
    rw [c_end hr32 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    rw [ck, decide_eq_false_iff_not] at c3
    have hD := fill hm w1 cLb1 (by omega)
    exact .done _ (outL_mg hpre hSt hA rfl rfl hm hpc okLbMg rLb1 hrestL g18 hD (by omega) (by omega) (by decide))
  · -- not below, the last element: the right half's head
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    have c3 := hc.2.2.1
    dsimp only at c3
    rw [c_pre hr31 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c1
    rw [c_end hr32 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    rw [ck, decide_eq_false_iff_not] at c3
    have hD := fill hm w2 cLb2 (by omega)
    exact .done _ (outL_ra hpre hSt hA rfl rfl hm hpc okLbRa rLb2 hrestL g18 g31 hD (by omega) (by omega)
      (by decide))
  · -- not below: the next element
    have c2 := hc.1
    dsimp only at c2
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_end hr32 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c2
    rw [ck, decide_eq_false_iff_not] at c3
    have hD := fill hm w3 cLb3 (by omega)
    exact .done _ (outL_la hpre hSt hA rfl rfl hm hpc okLbLa rLb3 hrestL g18 g31 g32 g33 hD (by omega) rfl hin)

/-- **From the left half's hole at `0`**: `tmp` into it, and the next element, the right half's head or the
merge. -/
theorem lz_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 lz (PLz rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 6 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, ⟨i, L, hi1, hil, hI, hp1, hpi, hsc, g32, g33, g37, gtmp, g35, -, hlt⟩,
    ⟨p0, R, hP0, hp0g, g31, hIR, hscR⟩⟩ := hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  have hsl := srcL_length hpre
  rw [hsl] at hil
  obtain ⟨e4, -⟩ := fixed45 hpre hA
  have hp0i : p0 ≤ i := by rw [g32, toNat_small (by omega)] at hp0g; exact hp0g
  have g18 : g 18 = lc m0 := loc_ghost hA rfl (r := 1) rfl (by decide +kernel)
  have r1 := loc1 (k := k) (A := lz) (g := g) (d := st.data) rfl g18
  obtain ⟨-, r2⟩ := hole_regs (k := k) (g' := g) (d := st.data) (B := lz) rfl
  rw [g35] at r2
  have hRl : 64 + 32 * (hl xs + (R.take p0).length) ≤ 1608 := by
    have := List.length_take_le' p0 R
    rw [hIR.1, srcR_length] at this
    omega
  have hr4 : (lz.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := e4
  have hr31 : (lz.envAt k g st.data).vars 31 = BitVec.ofNat 64 p0 := g31
  have hr32 : (lz.envAt k g st.data).vars 32 = BitVec.ofNat 64 i := g32
  have hg32 : (g 32).toNat = i := by rw [g32, toNat_small (by omega)]
  have hrestL := hole_rest (g := g) hpre hSt r1 r2 (m := 32) (by omega)
  have hw := wwLz
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨w0, w1⟩, w2⟩ := hw
  have fill : ∀ {Sy : SState} {st' : MachineState}, Match (lz.envAt k g st.data) Sy st'.data →
      writesWithin Sy (limI 2 0) = true → cpE Sy 2 0 tmpG = true →
      LeftDone rt σ xs m0 i p0 (holeAt L (1 - 1) i (L.getD i default)) R st'.data := by
    intro Sy st' hm hw hcp
    obtain ⟨hb, hv', hI', hsc', hR'⟩ := fillE hpre hSt hA rfl hm (o := 0) (t := 1 - 2) (lo := 0) (p := 1) r1 r2
      (by omega) (by omega) (by omega) hw hcp hdf hinv hv gtmp hI (by omega) hp1 hpi (by omega) hsc hlt
      (fun h => absurd h (by decide)) hRl (.inr (by omega)) hscR
    exact ⟨hb, hv', hI', hsc', by omega, hP0, by omega, hIR, hR'⟩
  have hin : (64 - i) * 2048 ≤ inner 6 g := by
    show _ ≤ (64 - min 64 (g 32).toNat) * 2048
    rw [hg32]; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wLz ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_pre hr31 hr4 (by omega) (by omega), decide_eq_true_eq] at c1
    rw [c_end hr32 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    have hD := fill hm w0 cLz0
    exact .done _ (outL_mg hpre hSt hA rfl rfl hm hpc okLzMg rLz0 hrestL g18 hD (by omega) (by omega) (by decide))
  · have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_pre hr31 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c1
    rw [c_end hr32 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    have hD := fill hm w1 cLz1
    exact .done _ (outL_ra hpre hSt hA rfl rfl hm hpc okLzRa rLz1 hrestL g18 g31 hD (by omega) (by omega)
      (by decide))
  · have c2 := hc.1
    dsimp only at c2
    rw [c_end hr32 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c2
    have hD := fill hm w2 cLz2
    exact .done _ (outL_la hpre hSt hA rfl rfl hm hpc okLzLa rLz2 hrestL g18 g31 g32 g33 hD (by omega) rfl hin)

end

end

end ProverAsm.Bus.X64.Sort.SmallE
