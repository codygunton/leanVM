module

public import ProverAsm.Bus.X64.Sort.SmallE.Exits

/-!
# `small_sort_general<(usize, F192)>`: the left half's insertion

`la_step`, `lb_step`, `lz_step`: from the head of step `i` (`la`), the inner loop (`lb`) and the hole at `0` (`lz`):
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
  rw [ev_not, ev_ultN (a := .var 31) (b := .bin .sub .W64 (.var 4) (.bin .shr .W64 (.var 4) (.lit 1))) (by rw [ev_var, h31]) (ev_nh h4 hn) hp (by omega)]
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
  have g18 : g 18 = lc m0 := loc_ghost hA rfl rfl (by decide +kernel)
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
      (al_lz (regs0 rfl ((show gOf (σLz wLa.S3 ++ σTmp 2) E 17 = g 17 from rfl).trans (base17 hA))) ((Env.base_eq (hole_regs (B := lz) rfl).1).trans g18)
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
      (al_lb (by omega) (regs0 rfl ((show gOf (σLb wLa.S3 ++ σTmp 2) E 17 = g 17 from rfl).trans (base17 hA))) f36 ((Env.base_eq (hole_regs (B := lb) rfl).1).trans g18)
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

end

end ProverAsm.Bus.X64.Sort.SmallE
