module

public import ProverX64V3Clmul.Shim.StartK.PhaseB
public import ProverX64V3Clmul.Shim.StartK.Vw
public import ProverX64V3Clmul.Shim.StartK.Copy12
public import ProverX64V3Clmul.Shim.StartK.Frames

/-!
# `start`'s phase C: the instructions, in the model and at the cuts

On the model's side, `start` past the names reserves the instructions' `Vec` (`afterNames_eq`), then
decodes the records (`decodeRest`): `leads_ops` (the `Vec` granted), `leads_ops_fail` (refused), and,
record by record, a decoded prefix grows (`mapM_take_succ`) or fails (`mapM_of_err`).

On the machine's side, the facts of phase C's cuts (`Shim/StartK/EntryCuts.lean`):

- `PVR`: `vec_with::<Op>`'s result in ghosts `120` to `122` (`VwOps`);
- `PL59`: the loop at record `j` with the first `j` instructions decoded (`OpsJ`), the record's
  address and the bytes left, the `Vec`'s pointer and length in the frame (`OpsPL`);
- `PDR`: after `decode_op`, its result at `16(%rsp)` (`StatusOpAt`);
- `PX80`: the result an `Op`, to store at slot `j`;
- `PC63`: every record decoded.

The record `j`'s twelve words are the input's (`instr_word`, `instr_rec`).
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.Shim ProverAsm.Model.Execute ProverAsm.Model.End ProverAsm.Model.End.Repr

@[expose] public section

/-! ## The model -/

/-- **`start` past the instructions**, decoded to `prog`: their `pc`s' check, the map's `Vec`, the
hint lists, then the rest. -/
def progRest (hd : Header) (ct : Contents) (names : List String) (prog : List Op) :
    Dec ProverAsm.Model.Shim.Program := do
  let lists ← checkPcs prog.length ct.hints none 0
  reserve
  let _ := lists
  let r ← groupHints names [] ct.hints ct.armSizes ct.hints.length
  restF hd ct names prog r

/-- **`start` past the instructions' `Vec`**: the records decoded, then `progRest`. -/
def decodeRest (hd : Header) (ct : Contents) (names : List String) :
    Dec ProverAsm.Model.Shim.Program := do
  let prog ← (ct.instructions.mapM decodeOp : Except Nat (List Op))
  progRest hd ct names prog

theorem afterNames_eq (hd : Header) (ct : Contents) (names : List String) :
    afterNames hd ct names = reserve >>= fun _ ↦ decodeRest hd ct names := rfl

theorem decodeRest_ok {hd : Header} {ct : Contents} {names : List String} {prog : List Op}
    (h : ct.instructions.mapM decodeOp = .ok prog) :
    decodeRest hd ct names = progRest hd ct names prog := by
  unfold decodeRest
  rw [h]
  rfl

theorem decodeRest_err {hd : Header} {ct : Contents} {names : List String} {s : Nat}
    (h : ct.instructions.mapM decodeOp = .error s) : decodeRest hd ct names = fail s := by
  unfold decodeRest
  rw [h]
  rfl

/-- A decoded prefix one record longer. -/
theorem mapM_take_succ {l : List (List Nat)} {j : Nat} (hj : j < l.length) {ps : List Op}
    {op : Op} (h1 : (l.take j).mapM decodeOp = .ok ps) (h2 : decodeOp l[j] = .ok op) :
    (l.take (j + 1)).mapM decodeOp = .ok (ps ++ [op]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.mapM_append, h1,
    List.mapM_cons, List.mapM_nil, h2]
  rfl

/-- A record that fails after a decoded prefix: the whole fails alike. -/
theorem mapM_of_err {l : List (List Nat)} {j : Nat} (hj : j < l.length) {ps : List Op} {s : Nat}
    (h1 : (l.take j).mapM decodeOp = .ok ps) (h2 : decodeOp l[j] = .error s) :
    l.mapM decodeOp = .error s := by
  conv_lhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]
  rw [List.mapM_append, h1, List.mapM_cons, h2]
  rfl

section
variable [Host] {c : SC}

/-- **The instructions' `Vec` granted**: `start` leads to `decodeRest` on the input's names. -/
theorem leads_ops (h : SHyp c) :
    Leads (start c.hd c.ct) [true, true] (decodeRest c.hd c.ct c.A.names) := by
  have h2 : Leads (afterNames c.hd c.ct c.A.names) [true] (decodeRest c.hd c.ct c.A.names) := by
    rw [afterNames_eq]
    exact Leads.bind Consumes.reserve_true
  exact (leads_names h).trans h2

/-- **The instructions' `Vec` refused**: `start` fails with `ALLOC_FAILED`. -/
theorem leads_ops_fail (h : SHyp c) : Leads (start c.hd c.ct) [true, false] (fail allocFailed) := by
  have h2 : Leads (afterNames c.hd c.ct c.A.names) [false] (fail allocFailed) := fun rest ↦ by
    rw [afterNames_eq]
    exact (Consumes.bind_error (f := fun _ ↦ decodeRest c.hd c.ct c.A.names)
      Consumes.reserve_false) rest
  exact (leads_names h).trans h2

/-- **A record failing**, after a decoded prefix: `start` fails with its status. -/
theorem leads_ops_err (h : SHyp c) {j : Nat} (hj : j < c.A.instructions.length) {ps : List Op}
    {s : Nat} (h1 : (c.A.instructions.take j).mapM decodeOp = .ok ps)
    (h2 : decodeOp c.A.instructions[j] = .error s) :
    Leads (start c.hd c.ct) [true, true] (fail s) := by
  have := (leads_ops h).trans (Leads.of_eq (decodeRest_err (hd := c.hd) (names := c.A.names)
    (ct := c.ct) (mapM_of_err hj h1 h2)))
  rwa [List.append_nil] at this

end

/-! ## The instruction records' words -/

/-- An instruction record is `12` words (`OpRec`). -/
theorem opRec_len {rec : List Nat} {ins : LeanVM.Semantics.LeanIsaInstruction} (h : OpRec rec ins) :
    rec.length = 12 := by
  cases ins <;> simp only [OpRec] at h
  · obtain ⟨_, _, _, -, -, -, rfl⟩ := h; simp [zeros]
  · obtain ⟨_, _, _, -, -, -, rfl⟩ := h; simp [zeros]
  · obtain ⟨_, -, rfl⟩ := h; simp [zeros, limbWords]
  · obtain ⟨_, _, _, -, -, -, rfl⟩ := h; simp [zeros]
  · obtain ⟨_, _, _, -, -, -, rfl⟩ := h; simp [zeros]
  · obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, rfl⟩ := h; rfl

/-- Every instruction record is `12` words. -/
theorem instrs_len {c : SC} (h : InputWith c) : ∀ r ∈ c.A.instructions, r.length = 12 := by
  obtain ⟨⟨⟨hl, hall⟩, -⟩, -⟩ := h
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  exact opRec_len (hall k hk (by rw [← hl]; exact hk))

theorem flatten_length12 {L : List (List Nat)} (hL : ∀ r ∈ L, r.length = 12) :
    L.flatten.length = 12 * L.length := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [List.flatten_cons, List.length_append, hL r List.mem_cons_self,
      ih fun r' h' ↦ hL r' (List.mem_cons_of_mem _ h'), List.length_cons]
    omega

/-- A word of a list of `12`-word records, flattened. -/
theorem flatten_get12 {L : List (List Nat)} (hL : ∀ r ∈ L, r.length = 12) :
    ∀ {a b : Nat}, a < L.length → b < 12 →
      L.flatten.getD (12 * a + b) 0 = (L.getD a []).getD b 0 := by
  induction L with
  | nil => intro a b ha; simp at ha
  | cons r L ih =>
    intro a b ha hb
    have hr : r.length = 12 := hL r List.mem_cons_self
    rw [List.flatten_cons]
    cases a with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
    | succ a =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hr,
        show 12 * (a + 1) + b - 12 = 12 * a + b by omega, ← List.getD_eq_getElem?_getD,
        ih (fun r' hr' ↦ hL r' (List.mem_cons_of_mem _ hr')) (by simpa using ha) hb]
      rfl

section
variable [Host] {c : SC}

theorem pI_lt (h : SHyp c) : c.pI < 2 ^ 64 := hdr_lt h (i := 0) (by decide)

theorem instrs_lt (h : SHyp c) : c.A.instructions.length < 2 ^ 32 :=
  (area_ok h (j := 0) (by decide)).1

/-- **Word `k` of the instructions' area**: its bytes the input's and data memory at the entry,
the word the flattened records' `k`th, not wrapping. -/
theorem instr_word (h : SHyp c) {k : Nat} (hk : k < 12 * c.A.instructions.length) :
    (∀ t < 8, c.R (BitVec.ofNat 64 (c.pI + 8 * k) + BitVec.ofNat 64 t) ∧
      (c.m0.dmem.get? (BitVec.ofNat 64 (c.pI + 8 * k) + BitVec.ofNat 64 t)).isSome) ∧
    wordOf c.m0.dmem (BitVec.ofNat 64 (c.pI + 8 * k)) 8 = c.A.instructions.flatten.getD k 0 ∧
    c.pI + 8 * k + 8 ≤ 2 ^ 64 := by
  have hlen := flatten_length12 (instrs_len h.input)
  have hw : WordArea c.R c.m0.dmem c.pI c.A.instructions.length c.A.instructions.flatten :=
    h.input.2.2.1
  obtain ⟨-, -, hb, hall⟩ := hw.2 (by omega)
  have hk' : k < c.A.instructions.flatten.length := by omega
  have hwk := hall k hk'
  have ha : at' (BitVec.ofNat 64 c.pI) (8 * k) = BitVec.ofNat 64 (c.pI + 8 * k) := by
    rw [at', BitVec.ofNat_add]
  rw [ha] at hwk
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pI_lt h)] at hb
  refine ⟨fun t ht ↦ ?_, ?_, by omega⟩
  · have hbt := hwk.2.1 t (by simp [leBytes]; omega)
    have hR := hwk.2.2 t (by simp [leBytes]; omega)
    exact ⟨hR, by rw [hbt]; rfl⟩
  · rw [natAt_wordOf hwk, List.getD_eq_getElem _ _ hk']

/-- **Byte `t` of record `j`**: the input's, data memory at the entry, not wrapping. -/
theorem instr_byte (h : SHyp c) {j t : Nat} (hj : j < c.A.instructions.length) (ht : t < 96) :
    c.R (BitVec.ofNat 64 (c.pI + 96 * j) + BitVec.ofNat 64 t) ∧
      (c.m0.dmem.get? (BitVec.ofNat 64 (c.pI + 96 * j) + BitVec.ofNat 64 t)).isSome ∧
      c.pI + 96 * j + 96 ≤ 2 ^ 64 := by
  obtain ⟨hb, -, -⟩ := instr_word h (k := 12 * j + t / 8) (by omega)
  have hlast := (instr_word h (k := 12 * j + 11) (by omega)).2.2
  have he : BitVec.ofNat 64 (c.pI + 8 * (12 * j + t / 8)) + BitVec.ofNat 64 (t % 8) =
      BitVec.ofNat 64 (c.pI + 96 * j) + BitVec.ofNat 64 t := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1
    omega
  rw [← he]
  exact ⟨(hb (t % 8) (by omega)).1, (hb (t % 8) (by omega)).2, by omega⟩

/-- **Record `j`'s words** in memory that keeps the input's bytes: the record's. -/
theorem instr_rec (h : SHyp c) {d : DataMem}
    (hd : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d.get? p = c.m0.dmem.get? p)
    {j : Nat} (hj : j < c.A.instructions.length) :
    (List.range 12).map (fieldOf d (BitVec.ofNat 64 (c.pI + 96 * j))) = c.A.instructions[j] := by
  have hlen : c.A.instructions[j].length = 12 := instrs_len h.input _ (List.getElem_mem hj)
  apply List.ext_getElem (by simp [hlen])
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  have ha : BitVec.ofNat 64 (c.pI + 96 * j) + BitVec.ofNat 64 (8 * i) =
      BitVec.ofNat 64 (c.pI + 8 * (12 * j + i)) := by
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  obtain ⟨hby, hw, -⟩ := instr_word h (k := 12 * j + i) (by omega)
  unfold fieldOf
  rw [ha, Shim.wordOf_congr fun t ht ↦ hd _ (hby t ht).1 (hby t ht).2, hw,
    flatten_get12 (instrs_len h.input) hj hi, List.getD_eq_getElem _ _ hj,
    List.getD_eq_getElem _ _ (by omega)]

end


/-! ## Bytes a leaf copies -/

/-- **The input byte a leaf's byte is**: byte `t` of `v` is byte `i` of ghost `x`, for `v` a ghost,
some of a value's bytes (`bytes`), a truncation or a zero extension of one. -/
def srcB : Sym → Nat → Option (Nat × Nat)
  | .var x, t => if t < 8 then some (x, t) else none
  | .un (.bytes s n) _ v, t => if t < n ∧ s + t < 8 then srcB v (s + t) else none
  | .un .trunc w v, t => if t < w.bytes then srcB v t else none
  | .un (.zext w') w v, t => if t < w'.bytes ∧ w'.bytes ≤ w.bytes then srcB v t else none
  | _, _ => none

/-- Two values whose low `t + 1` bytes agree have the same byte `t`. -/
theorem byteOf_of_mod {x y : BitVec 64} {t : Nat}
    (h : y.toNat % 2 ^ (8 * (t + 1)) = x.toNat % 2 ^ (8 * (t + 1))) : byteOf y t = byteOf x t := by
  rw [byteOf_mod, byteOf_mod]
  have e : ∀ n : Nat, n / 2 ^ (8 * t) % 256 = n % 2 ^ (8 * (t + 1)) / 2 ^ (8 * t) := fun n ↦ by
    rw [show 8 * (t + 1) = 8 * t + 8 by omega, Nat.pow_add, Nat.mod_mul_right_div_self]
  rw [e, e, h]

theorem srcB_sound [Kraken.Labels] (env : Env) :
    ∀ (v : Sym) (t x i : Nat), srcB v t = some (x, i) → byteOf (v.eval env) t = byteOf (env.vars x) i
  | .var y, t, x, i, h => by
    simp only [srcB] at h
    split at h
    · cases h; rfl
    · cases h
  | .un (.bytes s n) w v, t, x, i, h => by
    simp only [srcB] at h
    split at h
    · rename_i hc
      rw [← srcB_sound env v _ _ _ h]
      exact byteOf_bytesOf' _ hc.1 hc.2
    · cases h
  | .un .trunc w v, t, x, i, h => by
    simp only [srcB] at h
    split at h
    · rename_i hc
      rw [← srcB_sound env v _ _ _ h]
      show byteOf (NativeRustcX64.Sym.ext w (low w (v.eval env))) t = _
      refine byteOf_of_mod ?_
      rw [toNat_ext, toNat_low, bits_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
    · cases h
  | .un (.zext w') w v, t, x, i, h => by
    simp only [srcB] at h
    split at h
    · rename_i hc
      rw [← srcB_sound env v _ _ _ h]
      show byteOf (NativeRustcX64.Sym.ext w ((low w' (v.eval env)).zeroExtend w.bits)) t = _
      refine byteOf_of_mod ?_
      have hlt : (v.eval env).toNat % 2 ^ (8 * w'.bytes) < 2 ^ (8 * w.bytes) :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [toNat_ext, BitVec.toNat_setWidth, toNat_low, bits_eq, bits_eq, Nat.mod_eq_of_lt hlt,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
    · cases h
  | .un .not _ _, _, _, _, h | .un .neg _ _, _, _, _, h | .un .bswap _ _, _, _, _, h
  | .un (.sext _) _ _, _, _, _, h | .un .popcnt _ _, _, _, _, h | .un .clz _ _, _, _, _, h
  | .un .ctz _ _, _, _, _, h | .un .bsr _ _, _, _, _, h => by simp [srcB] at h
  | .lit _, _, _, _, h | .reg _, _, _, _, h | .ptr _ _, _, _, _, h | .label _, _, _, _, h
  | .load _ _ _, _, _, _, h | .loadx _ _ _ _, _, _, _, h | .retAddr, _, _, _, h
  | .vreg _ _, _, _, _, h | .bin _ _ _ _, _, _, _, h | .tern _ _ _ _ _, _, _, _, h
  | .ite _ _ _, _, _, _, h => by simp [srcB] at h

/-- **A leaf's `n` bytes from `o` of region `r` copy ghosts `x₀`, `x₀ + 1`, …, byte by byte.** -/
def copiedB (S : SState) (r o n x0 : Nat) : Bool :=
  (List.range n).all fun t ↦ match findWrite r (o + t) S.mem with
    | some (v, i) => srcB v i == some (x0 + t / 8, t % 8)
    | none => false

theorem copiedB_spec [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n x0 : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hn : o + n ≤ sz) (h : copiedB S r o n x0 = true) {t : Nat} (ht : t < n) :
    m.dmem.get? (b + BitVec.ofNat 64 (o + t)) = some (byteOf (env.vars (x0 + t / 8)) (t % 8)) := by
  have hc := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  rw [hm.mem r b sz hb (o + t) (by omega)]
  unfold memByte
  split at hc
  · rename_i v i hf
    simp only [beq_iff_eq] at hc
    simp only [hf, srcB_sound env v i _ _ hc]
  · cases hc

/-! ## Moved values -/

/-- **An `isa::Op` moved**: the 48 bytes at `b` in `d'` those at `a` in `d`. -/
theorem OpAt.move {d d' : DataMem} {a b : BitVec 64} {op : Op}
    (h : ∀ i < 48, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hop : DecodeOp.OpAt d a op) : DecodeOp.OpAt d' b op := by
  have hw : ∀ o w, o + w ≤ 48 → ProverAsm.Runtime.wordOf d' (b + BitVec.ofNat 64 o) w =
      ProverAsm.Runtime.wordOf d (a + BitVec.ofNat 64 o) w :=
    fun o w hw ↦ by
      unfold ProverAsm.Runtime.wordOf
      congr 1
      exact List.map_congr_left fun i hi ↦ by
        have := List.mem_range.mp hi
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, h _ (by omega)]
  have e1 : ∀ o, o < 48 → DecodeOp.byteAt d' b o = DecodeOp.byteAt d a o := fun o ho ↦ by
    unfold DecodeOp.byteAt; rw [h o ho]
  have e4 : ∀ o, o + 4 ≤ 48 → DecodeOp.u32At d' b o = DecodeOp.u32At d a o := fun o ho ↦ hw o 4 ho
  have e8 : ∀ o, o + 8 ≤ 48 → DecodeOp.u64At d' b o = DecodeOp.u64At d a o := fun o ho ↦ hw o 8 ho
  cases op <;>
    simp (disch := omega) only [DecodeOp.OpAt, DecodeOp.Offs3, e1, e4, e8] at hop ⊢ <;>
    exact hop

section
variable [Host] {c : SC}

/-- **The names' `Vec`** in memory that agrees on its buffer and on the input's areas. -/
theorem NamesVec.frame {d d' : DataMem} {g : Nat → BitVec 64} {names : List String}
    (hN : NamesVec c d g names) (hag : AgreeAt d d' (g 31) (16 * names.length))
    (hR : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d'.get? p = d.get? p) :
    NamesVec c d' g names := by
  obtain ⟨h1, h2, h3, h4, hat, hin⟩ := hN
  have hf : ∀ i, i < names.length →
      fieldOf d' (g 31 + BitVec.ofNat 64 (16 * i)) 0 = fieldOf d (g 31 + BitVec.ofNat 64 (16 * i)) 0 :=
    fun i hi ↦ (hag.shift (o := 16 * i) (m := 16) (by omega)).field (by omega)
  refine ⟨h1, h2, h3, h4, NamesAt.frame hat hag fun i hi t ht ↦ ?_, fun i hi t ht ↦ ?_⟩
  · obtain ⟨hRt, hmt⟩ := hin i hi t (ProverAsm.Model.Shim.length_toUTF8_toList _ ▸ ht)
    exact hR _ hRt hmt
  · rw [hf i hi]
    exact hin i hi t ht

/-- The names' `Vec` under ghosts that agree on its three. -/
theorem NamesVec.congr {d : DataMem} {g g' : Nat → BitVec 64} {names : List String}
    (hN : NamesVec c d g names) (h : ∀ k, 30 ≤ k → k < 33 → g' k = g k) : NamesVec c d g' names := by
  unfold NamesVec at hN ⊢
  rwa [h 30 (by decide) (by decide), h 31 (by decide) (by decide), h 32 (by decide) (by decide)]

end

/-! ## The cuts' facts -/

section
variable [Kraken.Labels]

/-- **`vec_with::<Op>`'s result** for `n` instructions in the ghosts `120` to `122`, the blocks
`new` it handed out: `ALLOC_FAILED` (the capacity word all ones, the status `4` at `24(%rsp)`), or the `Vec` of capacity `n` and length `0`, its pointer the dangling `8` for `n = 0`,
else a new block of `48 n` bytes. -/
def VwOps (c : SC) (d : DataMem) (n : Nat) (g : Nat → BitVec 64) (new : List HeapBlock) : Prop :=
  (g 120 = BitVec.ofNat 64 (2 ^ 64 - 1) ∧ BytesAt d (c.base + BitVec.ofNat 64 32) [4, 0, 0, 0] ∧
      new = []) ∨
    (g 120 = BitVec.ofNat 64 n ∧ g 122 = 0#64 ∧
      ((n = 0 ∧ g 121 = 8#64 ∧ new = []) ∨
        (n ≠ 0 ∧ g 121 ≠ 0#64 ∧ (g 121).toNat % 8 = 0 ∧ 48 * n + 8 ≤ 2 ^ 63 ∧
          new = [(g 121, 48 * n)])))

/-- **After `vec_with::<Op>`** (`vR`): the names' buffer and the new block `start`'s. -/
def PVR (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ new : List HeapBlock, SBase c (vecBlock 16 (g 30).toNat (g 31).toNat ++ new) d ∧
    NamesVec c d.dmem g c.A.names ∧ GA c 8 8 g ∧ VwOps c d.dmem c.A.instructions.length g new

/-- The `Vec<Op>`'s pointer and length (ghosts `34`, `35`) at `152(%rsp)` and `160(%rsp)`, byte by
byte. -/
def OpsPL (c : SC) (d : DataMem) (g : Nat → BitVec 64) : Prop :=
  ∀ i < 8, d.get? (c.base + BitVec.ofNat 64 (slot 152 + i)) = some (byteOf (g 34) i) ∧
    d.get? (c.base + BitVec.ofNat 64 (slot 160 + i)) = some (byteOf (g 35) i)

/-- **The instructions' loop's facts** with the first `j` records decoded to `ps`: the names' and
the instructions' buffers `start`'s, the names, the areas' ghosts, the `Vec`'s capacity the count
of records and `ps` its elements. -/
def OpsJ (c : SC) (d : MachineData) (g : Nat → BitVec 64) (j : Nat) (ps : List Op) : Prop :=
  (c.A.instructions.take j).mapM decodeOp = .ok ps ∧ ps.length = j ∧
    SBase c (nameOpBlocks g) d ∧ NamesVec c d.dmem g c.A.names ∧ GA c 8 8 g ∧
    (g 33).toNat = c.A.instructions.length ∧ 48 * c.A.instructions.length + 8 ≤ 2 ^ 63 ∧
    OpsVec d.dmem g ps ∧ OpsPL c d.dmem g

/-- **At the instructions' loop's head** (`l59`): record `j` next (its address, ghost `123`), the
bytes of the records left (`124`). -/
def PL59 (c : SC) (j : Nat) (ps : List Op) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  j < c.A.instructions.length ∧ OpsJ c d g j ps ∧ g 123 = BitVec.ofNat 64 (c.pI + 96 * j) ∧
    g 124 = BitVec.ofNat 64 (96 * (c.A.instructions.length - j))

/-- **After `decode_op`** (`dR`): its result on record `j` at `16(%rsp)`. -/
def PDR (c : SC) (j : Nat) (ps : List Op) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PL59 c j ps g d ∧ ∃ h : j < c.A.instructions.length,
    DecodeOp.StatusOpAt d.dmem (c.base + BitVec.ofNat 64 24) (decodeOp c.A.instructions[j])

/-- **The `Op` to store** (`x80`): record `j` decoded to `op`. -/
def PX80 (c : SC) (j : Nat) (ps : List Op) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PL59 c j ps g d ∧ ∃ (h : j < c.A.instructions.length) (op : Op),
    decodeOp c.A.instructions[j] = .ok op ∧ DecodeOp.OpAt d.dmem (c.base + BitVec.ofNat 64 24) op

/-- **The instructions decoded** (`c63`): every record, to `prog`. -/
def PC63 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ prog : List Op, c.A.instructions.mapM decodeOp = .ok prog ∧
    OpsJ c d g c.A.instructions.length prog

/-- **The instructions decoded**, whichever blocks `start` owns: `PC63` without `SBase`. -/
def PC63F (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ prog : List Op, c.A.instructions.mapM decodeOp = .ok prog ∧
    (c.A.instructions.take c.A.instructions.length).mapM decodeOp = .ok prog ∧ prog.length = c.A.instructions.length ∧
    NamesVec c d.dmem g c.A.names ∧ GA c 8 8 g ∧
    (g 33).toNat = c.A.instructions.length ∧ 48 * c.A.instructions.length + 8 ≤ 2 ^ 63 ∧
    OpsVec d.dmem g prog ∧ OpsPL c d.dmem g

end


section
variable [Host] {c : SC}

/-- `PC63` is `PC63F` and `SBase` with the names' and the instructions' blocks. -/
theorem PC63.facts {g : Nat → BitVec 64} {d : MachineData} (h : PC63 c g d) : PC63F c g d ∧ SBase c (nameOpBlocks g) d :=
  let ⟨prog, hmp, h1, h2, hb, hr⟩ := h
  ⟨⟨prog, hmp, h1, h2, hr⟩, hb⟩

/-- The instructions' loop's facts under ghosts that agree below `120`. -/
theorem OpsJ.congr {d : MachineData} {g g' : Nat → BitVec 64} {j : Nat} {ps : List Op}
    (hJ : OpsJ c d g j ps) (he : ∀ k, k < 120 → g' k = g k) : OpsJ c d g' j ps := by
  obtain ⟨h1, h2, hb, hN, hg, h33, hcap, hov, hpl⟩ := hJ
  have hnb : nameOpBlocks g' = nameOpBlocks g := by
    unfold nameOpBlocks
    rw [he 30 (by omega), he 31 (by omega), he 33 (by omega), he 34 (by omega)]
  refine ⟨h1, h2, by rw [hnb]; exact hb, hN.congr fun k h1 h2 ↦ he k (by omega),
    ⟨fun i hi ↦ by rw [he _ (by omega)]; exact hg.1 i hi, fun i hi ↦ by rw [he _ (by omega)]; exact hg.2 i hi⟩,
    by rw [he 33 (by omega)]; exact h33, hcap, ?_, ?_⟩
  · unfold OpsVec at hov ⊢
    rwa [he 33 (by omega), he 34 (by omega), he 35 (by omega)]
  · unfold OpsPL at hpl ⊢
    rwa [he 34 (by omega), he 35 (by omega)]

end

end

end ProverX64V3Clmul.Shim.StartK
