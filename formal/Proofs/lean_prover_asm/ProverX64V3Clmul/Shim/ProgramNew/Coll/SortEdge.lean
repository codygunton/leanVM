module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.SortKit
public import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `Program::new`'s sort: an edge's memory

What a leaf of the insertion sort does to the `Vec`'s buffer, from the walk's writes: an entry's 32
bytes copied one entry up (`copy32`, the hole moved down); the entry taken out written at the hole
(`elem_written`); every other entry's bytes kept (`sort_keep`). `next_sort`: an edge to a cut of
the sort whose region `11` lies in the buffer.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64 (usizeAt_of_bytes word_at)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **32 bytes of region `11` copied** from `src` to `dst` by four 8-byte writes of loads. -/
theorem copy32 {env : Env} {Sl : SState} {m : MachineData} (hm : Match env Sl m)
    {b : BitVec 64} {n : Nat} (hb : env.regions[11]? = some (b, n)) (hmap : Mapped env.mem0 b n)
    {src dst : Nat} (hs : src + 32 ≤ n) (hd : dst + 32 ≤ n)
    (hw : ∀ q < 4, ∀ t < 8,
      findWrite 11 (dst + 8 * q + t) Sl.mem = some (.load 11 (src + 8 * q) 8, t)) :
    ∀ t < 32, m.dmem.get? (b + BitVec.ofNat 64 (dst + t)) =
      env.mem0.get? (b + BitVec.ofNat 64 (src + t)) := by
  intro t ht
  have hq : t / 8 < 4 := by omega
  have ht8 : t % 8 < 8 := Nat.mod_lt _ (by decide)
  have e1 : dst + t = dst + 8 * (t / 8) + t % 8 := by omega
  have e2 : b + BitVec.ofNat 64 (src + t) =
      b + BitVec.ofNat 64 (src + 8 * (t / 8)) + BitVec.ofNat 64 (t % 8) := by
    rw [Repr.addr_add]; congr 2; omega
  rw [e1, hm.mem 11 b n hb _ (by omega)]
  unfold memByte
  rw [hw _ hq _ ht8]
  have hmp : Mapped env.mem0 (env.base 11 + BitVec.ofNat 64 (src + 8 * (t / 8))) 8 := fun i hi => by
    rw [Env.base_eq hb, Repr.addr_add]; exact hmap _ (by omega)
  simp only [Sym.eval]
  rw [ProverAsm.Bus.X64.LayoutTables.load_word hmp, Env.base_eq hb, e2]
  refine (get?_of_word (fun i hi => ?_) ht8).symm
  rw [Repr.addr_add]; exact hmap _ (by omega)

/-- **The entry `s` written** at region `11`'s base: its key, capacity, buffer and length from the
ghosts `98`, `99`, `100`, `96`. -/
theorem elem_written {env : Env} {Sl : SState} {m : MachineData} (hm : Match env Sl m)
    {b : BitVec 64} {n : Nat} (hb : env.regions[11]? = some (b, n)) (hn : 32 ≤ n) {s : Ent}
    (hS : SOk s env.vars)
    (w0 : ∀ t < 8, findWrite 11 (0 + t) Sl.mem = some (.var 98, t))
    (w8 : ∀ t < 8, findWrite 11 (8 + t) Sl.mem = some (.var 99, t))
    (w16 : ∀ t < 8, findWrite 11 (16 + t) Sl.mem = some (.var 100, t))
    (w24 : ∀ t < 8, findWrite 11 (24 + t) Sl.mem = some (.var 96, t)) :
    ElemAt m.dmem b s := by
  obtain ⟨h96, h98, h99, h100, hs1, hs3, hle, hlt⟩ := hS
  have hv : ∀ (j o v : Nat), o + 8 ≤ n → env.vars j = BitVec.ofNat 64 v → v < 2 ^ 64 →
      (∀ t < 8, findWrite 11 (o + t) Sl.mem = some (.var j, t)) → UsizeAt m.dmem (off b o) v := by
    intro j o v ho hj hv hw
    have := usizeAt_of_bytes (d := m.dmem) (a := off b o) (x := env.vars j) fun t ht =>
      word_at hm hb (off := o) ho hw t ht
    rwa [hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
  have u0 := hv 98 0 s.1 (by omega) h98 hs1 w0
  rw [show off b 0 = b from BitVec.add_zero _] at u0
  exact ⟨u0, hv 99 8 _ (by omega) h99 (by omega) w8, hv 100 16 _ (by omega) h100 hs3 w16,
    hv 96 24 _ (by omega) h96 (by omega) w24, hle, hlt⟩

omit [Kraken.Labels] in
/-- An entry's 32 bytes in region `11` at `b = B + 32 e0`, the buffer's entry `e0 + k`. -/
theorem entry_eq {B b : BitVec 64} {e0 k t : Nat} (hb : b = B + BitVec.ofNat 64 (32 * e0)) :
    b + BitVec.ofNat 64 (32 * k + t) = elemAddr B.toNat 32 (e0 + k) + BitVec.ofNat 64 t := by
  rw [elemAddr_eq, hb, Repr.addr_add, Repr.addr_add]
  congr 2
  ring

end


/-! ## Lists and addresses -/

/-- **The hole moved down**: entry `h - 1` copied to `h`, `s` put at `h - 1`, a permutation of `s`
put at `h`. -/
theorem hole_perm {α : Type} {ys : List α} {h : Nat} (hh : 1 ≤ h) (hlt : h < ys.length) (s : α) :
    ((ys.set h ys[h - 1]).set (h - 1) s).Perm (ys.set h s) := by
  have hl : h < (ys.set h s).length := by simpa using hlt
  have hl1 : h - 1 < (ys.set h s).length := by simp; omega
  have hz : (ys.set h s)[h] = s := by simp
  have hz1 : (ys.set h s)[h - 1] = ys[h - 1] := by
    rw [List.getElem_set_ne (by omega)]
  have := List.set_set_perm (as := ys.set h s) hl1 hl
  rw [hz, hz1, List.set_comm _ _ (by omega), List.set_set] at this
  exact this

/-- `32 h` less `32`, by the literal `2^64 - 32`. -/
theorem sub32_lit {h : Nat} (hh : 1 ≤ h) :
    BitVec.ofNat 64 (32 * h) + BitVec.ofNat 64 18446744073709551584 = BitVec.ofNat 64 (32 * (h - 1)) := by
  rw [show BitVec.ofNat 64 18446744073709551584 = - BitVec.ofNat 64 32 from by decide,
    ← BitVec.sub_eq_add_neg, show 32 * h = 32 * (h - 1) + 32 by omega, BitVec.ofNat_add,
    BitVec.add_sub_cancel]

/-- An entry's address less `32`. -/
theorem sub32_int (x : BitVec 64) {h : Nat} (hh : 1 ≤ h) :
    x + BitVec.ofNat 64 (32 * h) + BitVec.ofInt 64 (-32) = x + BitVec.ofNat 64 (32 * (h - 1)) := by
  rw [show BitVec.ofInt 64 (-32) = - BitVec.ofNat 64 32 from by decide, ← BitVec.sub_eq_add_neg,
    show 32 * h = 32 * (h - 1) + 32 by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
    BitVec.add_sub_cancel]

/-- An address plus a positive literal offset. -/
theorem add_int (x : BitVec 64) (a c : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofInt 64 (c : Int) = x + BitVec.ofNat 64 (a + c) := by
  rw [BitVec.ofInt_natCast, Repr.addr_add]

/-- Word `o` of entry `i + 1`, from entry `i`. -/
theorem entry_off (B : BitVec 64) (i o : Nat) :
    B + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (32 + o) = off (elemAddr B.toNat 32 (i + 1)) o := by
  rw [elemAddr_eq, off, Repr.addr_add, Repr.addr_add]
  congr 2
  ring

/-- Two addresses in a block that does not wrap: equal exactly when their offsets are. -/
theorem addr_eq_iff {B : BitVec 64} {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    B + BitVec.ofNat 64 a = B + BitVec.ofNat 64 c ↔ a = c := by
  constructor
  · intro h
    have := congrArg BitVec.toNat ((BitVec.add_right_inj B).mp h)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at this
  · rintro rfl; rfl

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A byte of a block the function holds is off the stack**, by `SortG`. -/
theorem buf_off_stack (hr : r.Ok rt S) {cj : Nat} {es ys : List Ent} {g : Nat → BitVec 64}
    {d : MachineData} (hs : SortG rt r cj es ys g d) {i : Nat} (hi : i < 32 * es.length) :
    ¬scratchRet r.m0 S (g 73 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hb, -⟩, -, -, -, -, -, -⟩ := hs
  obtain ⟨-, σ, -, -, -, -, ⟨-, how⟩, hnf, -, -⟩ := hb.2.2.2.2.2.2.2.2.2.2.2
  have hxv : (g 73, 32 * es.length) ∈ vecBlock 32 es.length (g 73).toNat := by
    have := mem_vecBlock (size := 32) (ptr := (g 73).toNat) (cap := es.length) (by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  exact live_off_stack hr.2 hnf (how _ (mem_nb_vec (List.mem_append_right (es.flatMap valBlock) hxv))).2.1 hi

/-- **The entries a leaf does not write are kept**: it writes the frame and bytes `[lo, hi)` of
region `11` (at entry `e0` of the buffer), apart from entry `i`. -/
theorem sort_keep (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S A P g st) (hA0 : A.rs[0]? = some (17, fsz + 8)) {cj : Nat} {es ys : List Ent}
    (hs : SortG rt r cj es ys g st.data) {d' : MachineData} {lim : List (Nat × Nat × Nat)}
    (hsame : SameOutside st.data.dmem d'.dmem (InLim (A.envAt r.k g st.data) lim))
    {e0 n : Nat} (h11 : (A.regions g)[11]? = some (g 73 + BitVec.ofNat 64 (32 * e0), n))
    (hn : 32 * e0 + n ≤ 32 * es.length) (hn0 : 0 < n)
    {i : Nat} (hi : i < es.length)
    (hlim : ∀ q ∈ lim, q = (0, 0, fsz) ∨
      (q.1 = 11 ∧ (32 * i + 32 ≤ 32 * e0 + q.2.1 ∨ 32 * e0 + q.2.2 ≤ 32 * i))) :
    ∀ t < 32, d'.dmem.get? (elemAddr (g 73).toNat 32 i + BitVec.ofNat 64 t) =
      st.data.dmem.get? (elemAddr (g 73).toNat 32 i + BitVec.ofNat 64 t) := by
  intro t ht
  have hnw := hs.2.2.2.2.2.2
  refine hsame _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  rcases hlim q hq with rfl | ⟨hq1, hout⟩
  · refine buf_off_stack hr hs (i := 32 * i + t) (by omega) ?_
    rw [← Repr.addr_add, ← elemAddr_eq]
    exact lim0_scratch hr.2 hS hA hA0 ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
  · replace hb : (A.regions g)[11]? = some (b, sz) := by rw [← hq1]; exact hb
    rw [h11, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    unfold NoWrap at hnw
    rw [elem_byte hnw hi ht, toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

/-- **A leaf's writes**, the frame and region `11` in the buffer, are on the stack or in the
buffer. -/
theorem lim_sort (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S A P g st) (hA0 : A.rs[0]? = some (17, fsz + 8)) {L : Nat}
    (hnw : NoWrap (g 73) (32 * L)) {o n : Nat}
    (h11 : (A.regions g)[11]? = some (g 73 + BitVec.ofNat 64 o, n)) (hon : o + n ≤ 32 * L)
    (hn0 : 0 < n) {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ q ∈ lim, q = (0, 0, fsz) ∨ (q.1 = 11 ∧ q.2.2 ≤ n)) {d : MachineData} :
    ∀ a, InLim (A.envAt r.k g d) lim a → scratchRet r.m0 S a ∨ InRange (g 73) (32 * L) a := by
  rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
  rcases hlim q hq with rfl | ⟨hq1, hhi⟩
  · exact .inl (lim0_scratch hr.2 hS hA hA0 ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · replace hb : (A.regions g)[11]? = some (b, sz) := by rw [← hq1]; exact hb
    rw [h11, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    unfold NoWrap at hnw
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    refine .inr ((inRange_iff hnw).mpr ⟨by omega, by omega⟩)

omit [Host] in
/-- The base regions of a cut with `mk`'s. -/
theorem rs_of_baseOk {c : Cut2} (h : BaseOk c = true) : ∀ j < 11, c.rs[j]? = baseRs[j]? := by
  intro j hj
  simp only [BaseOk, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1, List.getElem?_take_of_lt hj]

/-- **An edge to a cut of the sort whose region `11` lies in the buffer**, at `o`, `n` bytes. -/
theorem next_buf (hr : r.Ok rt S) (hS : fsz ≤ S) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At S A P g st) (hbA : BaseOk A = true) (hbB : BaseOk B = true)
    {Sl : SState} (hm : Match (A.envAt r.k g st.data) Sl st'.data)
    (hpc : st'.pc = Host.addrOf (r.k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 11 Sl lim = true) (hσ : ∀ j < 26, σ.lookup j = none)
    (hlen : B.rs.length = 12) (hborn : 11 ∈ B.born) (hbd : B.bounds = sAl)
    {l1 l2 : List (Nat × Nat × Nat)} (hl : A.dirty ++ lim = l1 ++ l2)
    (hc : l1.all (covered σ [] A B) = true)
    (hl2 : l2.all (fun q ↦ A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    {cj : Nat} {es ys : List Ent} (hs : SortG rt r cj es ys g st.data) {o n : Nat}
    (hon : o + n ≤ 32 * es.length) (hn : 0 < n)
    (h11 : (B.regions (gOf σ (A.envAt r.k g st.data)))[11]? = some (g 73 + BitVec.ofNat 64 o, n))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt r.k (gOf σ (A.envAt r.k g st.data)) st'.data) =
      (B.envAt r.k (gOf σ (A.envAt r.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt r.k g st.data)) st'.data) :
    r.At S B P' (gOf σ (A.envAt r.k g st.data)) st' := by
  have hrt := hs.1.1.2.2.2.2.2.2.2.2.2.2.2
  have hxv : (g 73, 32 * es.length) ∈ vecBlock 32 es.length (g 73).toNat := by
    have := mem_vecBlock (size := 32) (ptr := (g 73).toNat) (cap := es.length) (by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hB0 : B.rs[0]? = some (17, fsz + 8) := by rw [rs_of_baseOk hbB 0 (by decide)]; rfl
  refine hA.next_out hm hpc hok ?_ hal ?_ (cov_sort hA hl hc hl2 (fun a h => h) fun a h => .inr h) hP
  · exact fresh_blk hr.2 hS hA hbA hlen hborn
      (base_keep (gOf_lt26 hσ) (rs_of_baseOk hbA) (rs_of_baseOk hbB)) hrt
      (mem_nb_vec (List.mem_append_right (es.flatMap valBlock) hxv)) (o := o) (n := n) hon hn h11
      (hm.kept_ro hA.wf)
  · rw [hbd]; exact bd_sort hr hS (base0_of hA hB0 (hσ 17 (by decide)))

/-- **An edge to a cut of the phase without region `11`.** -/
theorem next_nob (hr : r.Ok rt S) (hS : fsz ≤ S) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At S A P g st) (hbB : BaseOk B = true)
    {Sl : SState} (hm : Match (A.envAt r.k g st.data) Sl st'.data)
    (hpc : st'.pc = Host.addrOf (r.k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 11 Sl lim = true) (hσ : σ.lookup 17 = none)
    (hlen : B.rs.length ≤ 11) (hbd : B.bounds = sAl) (hal : B.aliases = [])
    {l1 l2 : List (Nat × Nat × Nat)} (hl : A.dirty ++ lim = l1 ++ l2)
    (hc : l1.all (covered σ [] A B) = true)
    (hl2 : l2.all (fun q ↦ A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    (hP : P' (gOf σ (A.envAt r.k g st.data)) st'.data) :
    r.At S B P' (gOf σ (A.envAt r.k g st.data)) st' := by
  have hB0 : B.rs[0]? = some (17, fsz + 8) := by rw [rs_of_baseOk hbB 0 (by decide)]; rfl
  refine hA.next_out hm hpc hok (fresh2_none hlen) (fun q hq => by rw [hal] at hq; cases hq) ?_
    (cov_sort hA hl hc hl2 (fun a h => h) fun a h => .inr h) hP
  rw [hbd]; exact bd_sort hr hS (base0_of hA hB0 hσ)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
