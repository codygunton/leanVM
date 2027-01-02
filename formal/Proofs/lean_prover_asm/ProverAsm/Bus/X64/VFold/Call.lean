module

public import ProverAsm.Bus.X64.VFold.Loop
public import ProverAsm.Bus.X64.Products.Closure.KitLanes
public import ProverAsm.Bus.X64.Products.SpecsW

/-!
# `vertical::fold`'s task: `memcpy` and `memset` into the local area

`dst_call`: from a cut from `f` on, a leaf that calls a callee writing `n` bytes at RDI, the local
area's `o` (at most `N`, the leaf's write limit), RSP at the return slot, its scratch below the
local area. The cut after the call holds given what it says of the bytes: `memcpy` copies `src`'s
bytes there (`copy_call`), `memset` zeros (`zero_call`).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.Products.Closure

set_option Elab.async false

@[expose] public section

/-! ## A group copied into the local area -/

/-- A word is its bytes: words whose bytes agree, the first mapped, agree. -/
theorem word_congr {d1 d2 : DataMem} {a b : BitVec 64} (hm : Mapped d2 b 8)
    (h : ∀ t < 8, d1.get? (a + BitVec.ofNat 64 t) = d2.get? (b + BitVec.ofNat 64 t)) : word d1 a = word d2 b := by
  have hf : ∀ t < 8, d2.get? (b + BitVec.ofNat 64 t) = some ((d2.get? (b + BitVec.ofNat 64 t)).getD 0) := fun t ht => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm t ht)
    rw [hy, Option.getD_some]
  unfold word
  rw [loadInt_of_get? d1 a 8 _ fun t ht => (h t ht).trans (hf t ht), loadInt_of_get? d2 b 8 _ hf]

/-- Twelve words in memory are the words there. -/
theorem WordsAt.eq_word {d : DataMem} {a : BitVec 64} {w : Fin 3 → Fin 4 → BitVec 64} (h : WordsAt d a w)
    (k : Fin 3) (j : Fin 4) : w k j = word d (a + BitVec.ofNat 64 (32 * k.val + 8 * j.val)) :=
  (word_of_bytes fun t ht => by rw [addr_add]; exact h k j t ht).symm

/-- **A group in memory** is the group of its words: block `v`'s word `(k, j)` at
`96 v + 32 k + 8 j`. -/
theorem groupOf_words {d : DataMem} {a : BitVec 64} {G : Vertical.Group} (h : GroupAt d a (some G)) :
    G = groupOf fun v k j => word d (a + BitVec.ofNat 64 (96 * v.val + 32 * k.val + 8 * j.val)) := by
  funext jv p
  have hx : ∀ (h2 : Fin 2), ∃ w : Fin 3 → Fin 4 → BitVec 64,
      WordsAt d (off a (192 * jv.val + 96 * h2.val)) w ∧
      ∀ q : Fin 4, laneOf w q = G jv ⟨4 * h2.val + q.val, by omega⟩ := fun h2 => by
    obtain ⟨h0, h1⟩ := h jv
    match h2 with
    | ⟨0, _⟩ =>
      obtain ⟨w, hw, hl⟩ := words_of_x4At h0
      refine ⟨w, by simpa using hw, fun q => ?_⟩
      rw [hl]; simp [show q.val < 8 by omega]
    | ⟨1, _⟩ =>
      obtain ⟨w, hw, hl⟩ := words_of_x4At h1
      refine ⟨w, by rw [off, off, addr_add] at hw; simpa using hw, fun q => ?_⟩
      rw [hl]; simp [show 4 + q.val < 8 by omega]
  obtain ⟨w, hw, hl⟩ := hx ⟨p.val / 4, by omega⟩
  have e := hl ⟨p.val % 4, by omega⟩
  rw [show (⟨4 * (p.val / 4) + p.val % 4, _⟩ : Fin 8) = p from Fin.ext (by simp; omega)] at e
  rw [← e]
  show laneOf w _ = laneOf _ _
  congr 1
  funext k j
  rw [WordsAt.eq_word hw, off, addr_add]
  congr 3
  dsimp only
  omega

/-- **A group copied** to `l + o` (`d2`), its words the ghosts from `b`: the group. -/
theorem stG_copy {d d2 : DataMem} {src l : BitVec 64} {G : Vertical.Group} (hG : GroupAt d src (some G))
    (hm : Mapped d src 1536) {o : Nat}
    (hcp : ∀ j < 1536, d2.get? (l + BitVec.ofNat 64 (o + j)) = d.get? (src + BitVec.ofNat 64 j))
    {g : Nat → BitVec 64} {b : Nat} (hg : ∀ q < 192, g (b + q) = word d2 (l + BitVec.ofNat 64 (o + 8 * q))) :
    groupOf (fun v k j => g (b + (12 * v.val + 4 * k.val + j.val))) = G := by
  rw [groupOf_words hG]
  congr 1
  funext v k j
  rw [hg _ (by omega)]
  refine word_congr (fun t ht => by rw [addr_add]; exact hm _ (by omega)) fun t ht => ?_
  rw [addr_add, addr_add, show o + 8 * (12 * v.val + 4 * k.val + j.val) + t =
    o + (96 * v.val + 32 * k.val + 8 * j.val + t) by omega, hcp _ (by omega)]

/-- A group's 1536 bytes are data memory. -/
theorem GroupAt.mapped {d : DataMem} {a : BitVec 64} {G : Option Vertical.Group}
    (h : GroupAt d a G) : Mapped d a 1536 := by
  cases G with
  | none => exact h
  | some G =>
    intro j hj
    obtain ⟨h0, h1⟩ := h ⟨j / 192, by omega⟩
    by_cases hh : j % 192 < 96
    · have := X4At.mapped h0 (j % 192) hh
      rwa [off, addr_add, show 192 * (j / 192) + j % 192 = j by omega] at this
    · have := X4At.mapped h1 (j % 192 - 96) (by omega)
      rwa [off, off, addr_add, addr_add, show 192 * (j / 192) + (96 + (j % 192 - 96)) = j by omega] at this

section
variable [Host] {rt : Runtime} {S k : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- The stack below the entry's RSP: data memory at the entry. -/
theorem stack_mapped (hpre : VFoldPre rt S inputs r eq dst i inp m0) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m0).toNat - S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat + 8) :
    Mapped m0.dmem b n := by
  have hs := (pre_parts hpre).2.1
  have := stack_facts hpre
  intro j hj
  have e : b + BitVec.ofNat 64 j =
      rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (b.toNat - ((rspOf m0).toNat - S) + j) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rw [rsp_sub_toNat hpre le_rfl]; omega),
      rsp_sub_toNat hpre le_rfl]
    omega
  rw [e]
  exact hs.2.2 _ (by omega)

/-- A call leaf's writes: `dirtyB` and the return address's slot (region 9). -/
def dirtyC : List (Nat × Nat × Nat) := dirtyB ++ [(9, 0, 8)]

/-- **A call leaf's writes from a cut from `f` on** are `W`. -/
theorem W_dirtyC (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {c : Cut2}
    (hc : c.rs.take 10 = baseRs) {g : Nat → BitVec 64} (hf : Fixed m0 48 g) {d : MachineData}
    (hB : Base S inputs dst i m0 g d) {a : BitVec 64} (h : InLim (c.envAt k g d) dirtyC a) :
    W S inputs dst i m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [dirtyC, List.mem_append] at hq
  rcases hq with hq | hq
  · exact W_dirty hpre hS hc hf hB.loc ⟨q, hq, b, sz, hb, h1, h2⟩
  · simp only [List.mem_singleton] at hq
    subst hq
    obtain ⟨-, -, -, h9⟩ := regions_base (k := k) hc g d
    rw [h9] at hb; cases hb
    obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hB.loc
    have hsf := stack_facts hpre
    dsimp only at h1 h2
    rw [hB.ret, toNat_sub_ofNat (by omega)] at h1 h2
    exact w_of_stack hpre (by omega) (by omega)

/-- **A call leaf from a cut from `f` on keeps `Mem`**, its writes `dirtyC` and `ex`, which are `W`. -/
theorem mem_dirtyC (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {c : Cut2}
    (hc : c.rs.take 10 = baseRs) {Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 48 Out' H c P g st) (hB : Base S inputs dst i m0 g st.data)
    (hm : Match (c.envAt k g st.data) Sy st'.data) {ex : List (Nat × Nat × Nat)}
    (hex : ∀ a, InLim (c.envAt k g st.data) ex a → W S inputs dst i m0 a)
    (hlim : writesWithin Sy (ex ++ dirtyC) = true) : Mem S inputs dst i m0 st'.data := by
  refine mem_leaf hB.mem rfl hm hA.wf hlim fun a h => ?_
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rcases List.mem_append.mp hq with hq | hq
  · exact hex a ⟨q, hq, b, sz, hb, h1, h2⟩
  · exact W_dirtyC hpre hS hc hA.fixed hB ⟨q, hq, b, sz, hb, h1, h2⟩

omit [Host] in
/-- No byte is in no range. -/
theorem nil_W {env : Env} : ∀ a, InLim env [] a → W S inputs dst i m0 a :=
  fun _ ⟨_, hq, _⟩ => absurd hq List.not_mem_nil

/-- **A call's memory off the task's stack**: as at its cut, given the callee's writes below the
local area's `o + n` (`loc_call`'s `SameOutside`). -/
theorem stk_call (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {c : Cut2}
    (hc : c.rs.take 10 = baseRs) {Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {Sy : SState} (hA : At2 k m0 48 Out' H c P g st) (hB : Base S inputs dst i m0 g st.data)
    (hm : Match (c.envAt k g st.data) Sy st1.data) (hlim : writesWithin Sy dirtyC = true) {o n : Nat}
    (hon : o + n ≤ 8768) {d2 : MachineData}
    (hout : SameOutside st1.data.dmem d2.dmem
      (fun a => (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (g 23).toNat + o + n)) :
    ∀ a, ¬Stk m0 S a → d2.dmem.get? a = st.data.dmem.get? a := fun a ha => by
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hB.loc
  have hsf := stack_facts hpre
  rw [hout a fun h => ha ⟨h.1, by omega⟩]
  refine (hm.sameOutside_within hA.wf hlim) a fun h => ha ?_
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [dirtyC, List.mem_append] at hq
  rcases hq with hq | hq
  · exact stk_dirty hpre hS hc hA.fixed hB.loc ⟨q, hq, b, sz, hb, h1, h2⟩
  · simp only [List.mem_singleton] at hq
    subst hq
    obtain ⟨-, -, -, h9⟩ := regions_base (k := k) hc g st.data
    rw [h9] at hb; cases hb
    dsimp only at h1 h2
    rw [hB.ret, toNat_sub_ofNat (by omega)] at h1 h2
    exact ⟨by omega, by omega⟩

/-- A callee's stack, from the local area's return slot. -/
theorem stackOk_below (hpre : VFoldPre rt S inputs r eq dst i inp m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    {n : Nat} (h1 : (rspOf m0).toNat - S + n ≤ (rspOf d).toNat) (h2 : (rspOf d).toNat + 8 ≤ (rspOf m0).toNat) :
    StackOk d n := by
  have := stack_facts hpre
  have e : (rspOf d - BitVec.ofNat 64 n).toNat = (rspOf d).toNat - n := toNat_sub_ofNat (by omega)
  exact ⟨by omega, by omega, fun j hj => hk _
    (stack_mapped hpre (b := rspOf d - BitVec.ofNat 64 n) (n := n + 8) (by rw [e]; omega) (by rw [e]; omega) j hj)⟩

/-- **The calling rule and the library's fixed bytes at a call from a cut from `f` on** whose destination is in the local
area. -/
theorem loc_data (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {Sm : Nat} (hSm : Sm + 8888 ≤ S)
    {g : Nat → BitVec 64} {d d' : MachineData} (hB : Base S inputs dst i m0 g d) (hdf : d'.df = false)
    (hM : Mem S inputs dst i m0 d') (hrsp : rspOf d' = g 23 - BitVec.ofNat 64 8) {o n : Nat} (hon : o + n ≤ 8768)
    (hrdi : reg d' .rdi = g 23 + BitVec.ofNat 64 o) (hrdx : (reg d' .rdx).toNat = n) :
    DataRule rt (CopyMem Sm d') d' := by
  have hsf := stack_facts hpre
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hB.loc
  obtain ⟨hl1, -, hl3⟩ := id hB.loc
  have l8 : (rspOf d').toNat = (g 23).toNat - 8 := by rw [hrsp]; exact toNat_sub_ofNat (by omega)
  have eo : (g 23 + BitVec.ofNat 64 o).toNat = (g 23).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hsr : ∀ a, scratch m0 S a → scratchRet m0 S a := fun a h => by
    unfold scratchRet; unfold scratch at h; unfold InRange at h ⊢; omega
  refine hpre.2.2.2.2.sub (.of (by rw [l8]; omega) hdf) (fun a ha => hM a fun h => ha (h.imp_left (hsr a)))
    fun a h => .inl ((scratchRet_iff hpre).mpr ?_)
  rcases h with h | h
  · rw [hrdi, hrdx, inRange_iff (by rw [eo]; omega), eo] at h
    omega
  · have e : (rspOf d' - BitVec.ofNat 64 Sm).toNat = (rspOf d').toNat - Sm := toNat_sub_ofNat (by omega)
    unfold scratchRet at h
    rw [inRange_iff (by rw [e]; omega), e] at h
    omega

/-- **A call from a cut from `f` on writing the local area's `[o, o + n)`** (a callee with the
scratch stack `Sm`, whose return `Qc` keeps memory outside RDI's `n` bytes and
its scratch, and the callee-saved registers), from `A` (its regions 8 and 9 the local area and the
return slot, born there); at `B`, given `Qc`, `Mem`, and memory as before outside the stack from the
entry's `S` bytes below to the write's end. -/
theorem loc_call (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {Sm : Nat} {l : Label}
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    {Wc : MachineData → BitVec 64 → Prop} (hspec : SpecW C (Kraken.Labels.label! l) Pc Qc Wc)
    (hSm : Sm + 8888 ≤ S) {A B : Cut2} (hAc : A.rs.take 10 = baseRs)
    (hAb : A.born = [8, 9]) {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st) (hB : Base S inputs dst i m0 g st.data)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {n : Nat}
    (hWc : ∀ q, Wc st1.data q → InRange (reg st1.data .rdi) n q ∨ scratchRet st1.data Sm q)
    {o N : Nat} (hon : o + N ≤ 8768) (hnN : n ≤ N) (hrdi : reg st1.data .rdi = g 23 + BitVec.ofNat 64 o)
    (hrsp : rspOf st1.data = g 23 - BitVec.ofNat 64 8)
    (hPc : StackOk st1.data Sm → st1.data.df = false → StackOk st1.data 0 →
      Mapped st1.data.dmem (reg st1.data .rdi) n → NoWrap (reg st1.data .rdi) n →
      Apart (reg st1.data .rdi) n (rspOf st1.data) 8 → Pc st1.data)
    (hQc : ∀ m', Qc st1.data m' → SameOutside st1.data.dmem m'.dmem
        (fun a => InRange (reg st1.data .rdi) n a ∨ scratch st1.data Sm a) ∧ Kept st1.data.dmem m'.dmem ∧
      (∀ r, calleeSaved r = true → m'.regs.get64 r = st1.data.regs.get64 r) ∧ m'.df = false)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {ex : List (Nat × Nat × Nat)} (hex : ∀ a, InLim (A.envAt k g st.data) ex a → W S inputs dst i m0 a)
    (hok : callOk2 σ res resM A B p Sy (ex ++ dirtyC) [(8, o, o + N)] [] = true)
    (hcv : (A.dirty ++ dirtyB ++ (ex ++ [(8, o, o + N)])).all (covered σ (exOf res resM) A B) = true)
    (hnext : ∀ st2 : MachineState, Qc st1.data st2.data → Mem S inputs dst i m0 st2.data → st2.data.df = false →
      SameOutside st1.data.dmem st2.data.dmem
        (fun a => (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (g 23).toNat + o + n) →
      Fresh2 m0 st2.data (Out S m0) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually C.tr (fun st2 =>
      At2 k m0 48 (Out S m0) (Hv inputs dst i m0) B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hsf := stack_facts hpre
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hB.loc
  obtain ⟨-, -, hl3⟩ := id hB.loc
  obtain ⟨-, -, h8, h9⟩ := regions_base (k := k) hAc g st.data
  have l8 : (g 23 - BitVec.ofNat 64 8).toNat = (g 23).toNat - 8 := toNat_sub_ofNat (by omega)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw : writesWithin Sy (ex ++ dirtyC) = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hM1 : Mem S inputs dst i m0 st1.data := mem_dirtyC hpre hS hAc hA hB hm hex hw
  have eo : (g 23 + BitVec.ofNat 64 o).toNat = (g 23).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hPc' : Pc st1.data := by
    refine hPc (stackOk_below hpre hk0 (n := Sm) (by rw [hrsp, l8]; omega) (by rw [hrsp, l8]; omega))
      ((hm.df).trans hB.df)
      (stackOk_below hpre hk0 (n := 0) (by rw [hrsp, l8]; omega) (by rw [hrsp, l8]; omega)) ?_ ?_ ?_
    · rw [hrdi]
      intro j hj; rw [addr_add]; exact hk1 _ (hA.wf.mapped 8 (g 23) 8768 h8 (o + j) (by omega))
    · rw [hrdi]; unfold NoWrap; rw [eo]; omega
    · rw [hrdi, hrsp]; unfold Apart; rw [eo, l8]; omega
  have hsc : ∀ {a : BitVec 64}, scratch st1.data Sm a →
      (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (g 23).toNat - 8 := fun h => by
    unfold scratch at h
    rw [hrsp] at h
    have e : (g 23 - BitVec.ofNat 64 8 - BitVec.ofNat 64 Sm).toNat = (g 23).toNat - 8 - Sm := by
      rw [toNat_sub_ofNat (by rw [l8]; omega), l8]
    rw [inRange_iff (by rw [e]; omega), e] at h
    omega
  have hdst : ∀ {a : BitVec 64}, InRange (reg st1.data .rdi) n a →
      (g 23).toNat + o ≤ a.toNat ∧ a.toNat < (g 23).toNat + o + n := fun h => by
    rw [hrdi, inRange_iff (by rw [eo]; omega), eo] at h; omega
  have hWr : ∀ q, Wc st1.data q → C.Wr q := fun q hq => by
    have h1 := hpre.1.2.1.1
    obtain ⟨-, h3, h4⟩ := id hB.loc
    have hr : (rspOf st1.data).toNat = (g 23).toNat - 8 := by rw [hrsp, l8]
    rcases hWc q hq with h | h
    · rw [hrdi] at h
      exact Products.Closure.wIn_rng (S := S) (outs := outs inputs dst i m0) hpre.1.2.1 (by rw [eo]; omega) (by rw [eo]; omega) h
    · exact Products.Closure.wIn_below (S := S) (outs := outs inputs dst i m0) hpre.1.2.1 (by rw [hr]; omega) (by rw [hr]; omega) h
  refine At2.callR (tr := C.tr) hA hm hpc (SpecW.specR hspec) ⟨hPc', hWr⟩ rfl (B := B) (P' := P') (H' := Hv inputs dst i m0) (σ := σ) (res := res)
    (resM := resM) (p := p) (lim := ex ++ dirtyC) (clim := [(8, o, o + N)]) (cp := []) (Rc := scratch st1.data Sm)
    hok fun st2 hq => ?_
  obtain ⟨hso, hkept, hsaved, hdf2⟩ := hQc _ hq
  have hch : ∀ a, ¬InRange (reg st1.data .rdi) n a → ¬scratch st1.data Sm a →
      st2.data.dmem.get? a = st1.data.dmem.get? a := fun a h1 h2 => hso a fun h => h.elim h1 h2
  have hout : SameOutside st1.data.dmem st2.data.dmem
      (fun a => (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (g 23).toNat + o + n) := fun a ha =>
    hch a (fun h => ha (by have := hdst h; omega)) (fun h => ha (by have := hsc h; omega))
  have hM2 : Mem S inputs dst i m0 st2.data := fun a ha => by
    rw [← hM1 a ha]
    refine hout a fun h => ha (w_of_stack hpre h.1 (by omega))
  obtain ⟨hfr, hal, hbd, hP⟩ := hnext st2 hq hM2 hdf2 hout
  refine ⟨⟨fun a ha => hch a (fun h => ha (.inl ⟨_, List.mem_singleton_self _, g 23, 8768, h8,
      (hdst h).1, by have := (hdst h).2; dsimp only; omega⟩)) (fun h => ha (.inr (.inl h))),
    fun a h => .inl ((Out_iff hpre (by omega)).mpr (by have := hsc h; omega)), fun r' b n' hr j hj h => ?_,
    hkept, hsaved⟩, (fun c hc => by cases hc), hfr, hal, hbd, ?_, hP⟩
  · -- the callee's scratch misses `A`'s regions
    have hs := hsc h
    by_cases hb : r' ∈ A.born
    · rw [hAb] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · rw [h8] at hr; cases hr
        rw [toNat_add_ofNat _ _ (by omega)] at hs; omega
      · rw [h9] at hr; cases hr
        rw [hB.ret, toNat_add_ofNat _ _ (by rw [l8]; omega), l8] at hs; omega
    · exact hA.outer r' b n' hr hb j hj ((Out_iff hpre (by omega)).mpr (by omega))
  · intro a h
    rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
    · simp only [dirtyC, List.append_assoc, List.mem_append, List.mem_singleton] at hq
      by_cases h9q : q = (9, 0, 8)
      · subst h9q
        rw [h9] at hb; cases hb
        dsimp only at h1 h2
        rw [hB.ret, l8] at h1 h2
        exact .inr (.inr (.inl ((Out_iff hpre (by omega)).mpr (by omega))))
      · refine .inl (covered_all (gC_gok _ _ _ _ _) hcv ⟨q, ?_, b, sz, hb, h1, h2⟩)
        simp only [List.append_assoc, List.mem_append, List.mem_singleton]
        rcases hq with hq | hq | hq | hq | hq
        · exact .inl hq
        · exact .inr (.inr (.inl hq))
        · exact .inr (.inl hq)
        · exact absurd hq h9q
        · exact .inr (.inr (.inr hq))
    · exact .inr (.inl h)


/-- **A call writing `n` bytes `bs` to the local area's `o`** (`memcpy`, `memset`: a callee with
the scratch stack `Sm`, whose postcondition gives the bytes at RDI and keeps the rest), from a cut
from `f` on (`loc_call`); at `B`, given the bytes, `Mem`, and memory as before outside the stack
from the entry's `S` bytes below to the write's end. -/
theorem dst_call (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {Sm : Nat} {l : Label}
    {Pc : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : SpecW C (Kraken.label! l) (fun m ↦ Pc m ∧ StackOk m Sm ∧ DataRule rt (CopyMem Sm m) m)
      (fun m m' ↦ UpToScratch Sm Q m m' ∧ m'.df = false) (CopyMem Sm))
    (hSm : Sm + 8888 ≤ S) {A B : Cut2} (hAc : A.rs.take 10 = baseRs)
    (hAb : A.born = [8, 9]) {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st) (hB : Base S inputs dst i m0 g st.data)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {o n N : Nat} (hon : o + N ≤ 8768) (hnN : n ≤ N) (hrdi : reg st1.data .rdi = g 23 + BitVec.ofNat 64 o)
    (hrdx : (reg st1.data .rdx).toNat = n) (hrsp : rspOf st1.data = g 23 - BitVec.ofNat 64 8)
    (hPc : StackOk st1.data 0 → Mapped st1.data.dmem (reg st1.data .rdi) n → NoWrap (reg st1.data .rdi) n →
      Apart (reg st1.data .rdi) n (rspOf st1.data) 8 → Pc st1.data)
    {bs : List UInt8} (hbs : bs.length = n)
    (hQ : ∀ m', Q st1.data m' → BytesAt m'.dmem (reg st1.data .rdi) bs ∧
      SameOutside st1.data.dmem m'.dmem (InRange (reg st1.data .rdi) n) ∧ Saved st1.data m')
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {ex : List (Nat × Nat × Nat)} (hex : ∀ a, InLim (A.envAt k g st.data) ex a → W S inputs dst i m0 a)
    (hok : callOk2 σ res resM A B p Sy (ex ++ dirtyC) [(8, o, o + N)] [] = true)
    (hcv : (A.dirty ++ dirtyB ++ (ex ++ [(8, o, o + N)])).all (covered σ (exOf res resM) A B) = true)
    (hnext : ∀ st2 : MachineState, Mem S inputs dst i m0 st2.data → st2.data.df = false →
      (∀ j (hj : j < bs.length), st2.data.dmem.get? (g 23 + BitVec.ofNat 64 (o + j)) = some bs[j]) →
      SameOutside st1.data.dmem st2.data.dmem
        (fun a => (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (g 23).toNat + o + n) →
      Fresh2 m0 st2.data (Out S m0) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually C.tr (fun st2 =>
      At2 k m0 48 (Out S m0) (Hv inputs dst i m0) B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hsf := stack_facts hpre
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hB.loc
  obtain ⟨-, -, hl3⟩ := id hB.loc
  have l8 : (g 23 - BitVec.ofNat 64 8).toNat = (g 23).toNat - 8 := toNat_sub_ofNat (by omega)
  have eo : (g 23 + BitVec.ofNat 64 o).toNat = (g 23).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hsc : ∀ {a : BitVec 64}, scratch st1.data Sm a → a.toNat < (g 23).toNat - 8 := fun h => by
    unfold scratch at h
    rw [hrsp] at h
    have e : (g 23 - BitVec.ofNat 64 8 - BitVec.ofNat 64 Sm).toNat = (g 23).toNat - 8 - Sm := by
      rw [toNat_sub_ofNat (by rw [l8]; omega), l8]
    rw [inRange_iff (by rw [e]; omega), e] at h
    omega
  have hw : writesWithin Sy (ex ++ dirtyC) = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hM1 : Mem S inputs dst i m0 st1.data := mem_dirtyC hpre hS hAc hA hB hm hex hw
  refine loc_call hpre hS (Qc := fun m m' => UpToScratch Sm Q m m' ∧ m'.df = false) hspec hSm hAc hAb hA hB hm hpc (fun q hq => copyW_sub rfl hrdx hq) hon hnN hrdi hrsp
    (fun hs hdf h0 hdm hdn hdr => ⟨hPc h0 hdm hdn hdr, hs,
      loc_data hpre hS hSm hB hdf hM1 hrsp (by omega) hrdi hrdx⟩) (fun m' hq => ?_) hex hok hcv
    fun st2 hq hM2 hdf2 hout => hnext st2 hM2 hdf2 (fun j hj => ?_) hout
  · obtain ⟨⟨⟨dm, hq', hscr⟩, hkept⟩, hdf2⟩ := hq
    obtain ⟨-, hso, hsaved⟩ := hQ _ hq'
    refine ⟨fun a ha => ?_, hkept, hsaved.1, hdf2⟩
    rw [hscr a fun h => ha (.inr h)]
    exact hso a fun h => ha (.inl h)
  · obtain ⟨⟨⟨dm, hq', hscr⟩, -⟩, -⟩ := hq
    obtain ⟨hbytes, -, -⟩ := hQ _ hq'
    have ea : g 23 + BitVec.ofNat 64 (o + j) = reg st1.data .rdi + BitVec.ofNat 64 j := by
      rw [hrdi, addr_add]
    rw [ea, hscr _ (fun h => by
        have := hsc h
        rw [hrdi, toNat_add_ofNat _ _ (by rw [eo]; omega), eo] at this; omega)]
    exact hbytes j hj

/-- **`memcpy` from a cut from `f` on** (`dst_call`): `n` bytes from `src` to the local area's `o`;
at `B`, given the copy. -/
theorem copy_call (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {Sm : Nat}
    (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {A B : Cut2} (hAc : A.rs.take 10 = baseRs)
    (hAb : A.born = [8, 9]) {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st) (hB : Base S inputs dst i m0 g st.data)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" B.i))
    {o n N : Nat} (hon : o + N ≤ 8768) (hnN : n ≤ N) (hrdi : reg st1.data .rdi = g 23 + BitVec.ofNat 64 o)
    (hrdx : (reg st1.data .rdx).toNat = n) (hrsp : rspOf st1.data = g 23 - BitVec.ofNat 64 8) {src : BitVec 64}
    (hrsi : reg st1.data .rsi = src) (hsm : Mapped st1.data.dmem src n) (hsn : NoWrap src n)
    (hsa : Apart (g 23 + BitVec.ofNat 64 o) n src n)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {ex : List (Nat × Nat × Nat)} (hex : ∀ a, InLim (A.envAt k g st.data) ex a → W S inputs dst i m0 a)
    (hok : callOk2 σ res resM A B p Sy (ex ++ dirtyC) [(8, o, o + N)] [] = true)
    (hcv : (A.dirty ++ dirtyB ++ (ex ++ [(8, o, o + N)])).all (covered σ (exOf res resM) A B) = true)
    (hnext : ∀ st2 : MachineState, Mem S inputs dst i m0 st2.data → st2.data.df = false →
      (∀ j < n, st2.data.dmem.get? (g 23 + BitVec.ofNat 64 (o + j)) = st1.data.dmem.get? (src + BitVec.ofNat 64 j)) →
      SameOutside st1.data.dmem st2.data.dmem
        (fun a => (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (g 23).toNat + o + n) →
      Fresh2 m0 st2.data (Out S m0) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually C.tr (fun st2 =>
      At2 k m0 48 (Out S m0) (Hv inputs dst i m0) B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hlen : (bytesOf st1.data.dmem src n).length = n := by
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]
  refine dst_call hpre hS hcpy hSm hAc hAb hA hB hm hpc hon hnN hrdi hrdx hrsp
    (fun h0 hdm hdn hdr => ⟨h0, by rw [hrdx]; exact hdm, by rw [hrsi, hrdx]; exact hsm, by rw [hrdx]; exact hdn,
      by rw [hrsi, hrdx]; exact hsn, by rw [hrdi, hrsi, hrdx]; exact hsa, by rw [hrdx]; exact hdr⟩)
    (bs := bytesOf st1.data.dmem src n) hlen
    (fun m' h => ⟨by rw [← hrsi, ← hrdx]; exact h.2.1, by rw [← hrdx]; exact h.2.2.1, h.2.2.2⟩)
    hex hok hcv fun st2 hM2 hdf2 hcp hout => hnext st2 hM2 hdf2 (fun j hj => by
      rw [hcp j (by rw [hlen]; exact hj)]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hsm j hj)
      rw [hy, Option.getD_some]) hout

/-- **`memset` to zero from a cut from `f` on** (`dst_call`): `n` zero bytes at the local area's
`o`; at `B`, given them. -/
theorem zero_call (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {Sm : Nat}
    (hset : MemsetW C rt Sm) (hSm : Sm + 8888 ≤ S) {A B : Cut2} (hAc : A.rs.take 10 = baseRs)
    (hAb : A.born = [8, 9]) {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st) (hB : Base S inputs dst i m0 g st.data)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memset" B.i))
    {o n N : Nat} (hon : o + N ≤ 8768) (hnN : n ≤ N) (hrdi : reg st1.data .rdi = g 23 + BitVec.ofNat 64 o)
    (hrdx : (reg st1.data .rdx).toNat = n) (hrsp : rspOf st1.data = g 23 - BitVec.ofNat 64 8)
    (hrsi : (reg st1.data .rsi).toNat = 0)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {ex : List (Nat × Nat × Nat)} (hex : ∀ a, InLim (A.envAt k g st.data) ex a → W S inputs dst i m0 a)
    (hok : callOk2 σ res resM A B p Sy (ex ++ dirtyC) [(8, o, o + N)] [] = true)
    (hcv : (A.dirty ++ dirtyB ++ (ex ++ [(8, o, o + N)])).all (covered σ (exOf res resM) A B) = true)
    (hnext : ∀ st2 : MachineState, Mem S inputs dst i m0 st2.data → st2.data.df = false →
      (∀ j < n, st2.data.dmem.get? (g 23 + BitVec.ofNat 64 (o + j)) = some 0) →
      SameOutside st1.data.dmem st2.data.dmem
        (fun a => (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (g 23).toNat + o + n) →
      Fresh2 m0 st2.data (Out S m0) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually C.tr (fun st2 =>
      At2 k m0 48 (Out S m0) (Hv inputs dst i m0) B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hz : UInt8.ofNat (reg st1.data .rsi).toNat = 0 := by
    rw [hrsi]
    rfl
  refine dst_call hpre hS hset hSm hAc hAb hA hB hm hpc hon hnN hrdi hrdx hrsp
    (fun h0 hdm hdn hdr => ⟨h0, by rw [hrdx]; exact hdm, by rw [hrdx]; exact hdn, by rw [hrdx]; exact hdr⟩)
    (bs := List.replicate n (UInt8.ofNat (reg st1.data .rsi).toNat)) List.length_replicate
    (fun m' h => ⟨by rw [← hrdx]; exact h.2.1, by rw [← hrdx]; exact h.2.2.1, h.2.2.2⟩)
    hex hok hcv fun st2 hM2 hdf2 hcp hout => hnext st2 hM2 hdf2 (fun j hj => by
      rw [hcp j (by rw [List.length_replicate]; exact hj), List.getElem_replicate, hz]) hout

end

end

end ProverAsm.Bus.X64.VFold
