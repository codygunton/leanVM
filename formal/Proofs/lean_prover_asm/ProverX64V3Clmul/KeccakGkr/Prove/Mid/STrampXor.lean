module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampFold

/-!
# `step_sums`' sums trampoline: a block's XORs (x86-64)

Back from `fold_group`, the trampoline XORs `out`'s `64` rows into the block's entries, row `q` into
entry `stepOf q`'s half of the group's table (`c170`, region `11` the block's entries from that
half): `E` addition is limb XOR (`limbV_add`), so the block goes from `BufAt … b` to `BufAt … (b + 1)`
(`xor_bufAt`, through `SumsLayout.bufAt_block`).

- `kBytes`, `eBytes`: an element's bytes, limb by limb, as `Sym.byteOf`s;
- `half_xor`: a leaf whose region `11` word is the XOR of its old word and `out`'s holds their sum;
- `out_keep`: a leaf that writes no byte of `out` keeps it;
- `edge133`, `edge142`, `edge153`: the calls' returns to the join `c164`;
- `edge164`: the join to the XORs, region `11` the block's half entries (`LX`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.STramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (RtNow)
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure04 (code)
open ProverX64V3Clmul.KeccakGkr.Prove.VTramp (gOf_keep' gOf_given' inLim_one eval_var eval_add
  eval_mul eval_lit)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (wordAt_of_byteOfs)
open ProverAsm.Model.KeccakGkr (stepOf stepInv)
open LeanVM.Parameters (E K)

/-! ## An element's bytes -/

public section

/-- An element's limb `j`'s lane, as a word. -/
def limbV (a : E) : Nat → BitVec 64
  | 0 => a.c0.lane.toBitVec
  | 1 => a.c1.lane.toBitVec
  | _ => a.c2.lane.toBitVec

theorem limbV_add (a b : E) (j : Nat) : limbV (a + b) j = limbV a j ^^^ limbV b j := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- A `K` word's 8 bytes are its lane's `Sym.byteOf`s. -/
theorem kBytes (y : K) : y.toBytes = (List.range 8).map (Sym.byteOf y.lane.toBitVec) := by
  apply List.ext_getElem (by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes])
  intro i h1 h2
  have hi : i < 8 := by simpa using h2
  simp only [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_map, List.getElem_range,
    Sym.byteOf]
  apply UInt8.toNat_inj.mp
  rw [ProverAsm.Model.KeccakGkr.toNat_byte _ hi, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow,
    UInt64.toNat_toBitVec]

/-- **Byte `8 j + c` of an element** is byte `c` of its limb `j`. -/
theorem eBytes (a : E) {j c : Nat} (hj : j < 3) (hc : c < 8) :
    a.toBytes[8 * j + c]? = some (Sym.byteOf (limbV a j) c) := by
  have e : a.toBytes = (List.range 8).map (Sym.byteOf (limbV a 0)) ++
      (List.range 8).map (Sym.byteOf (limbV a 1)) ++ (List.range 8).map (Sym.byteOf (limbV a 2)) := by
    show K.toBytes _ ++ K.toBytes _ ++ K.toBytes _ = _
    rw [kBytes, kBytes, kBytes]
    rfl
  rw [e]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rw [List.append_assoc, List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega)]
    simp [hc]
  · rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_range]; omega),
      List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
    simp [hc, show 8 * 1 + c - 8 = c by omega]
  · rw [List.getElem?_append_right (by simp only [List.length_append, List.length_map, List.length_range]; omega)]
    simp [hc, show 8 * 2 + c - 16 = c by omega]

theorem eBytes_length (a : E) : a.toBytes.length = 24 := SumsLayout.toBytes_length a

/-- Limb `j`'s word of an element in memory. -/
theorem limb_word {d : DataMem} {p : BitVec 64} {a : E} (h : BytesAt d p a.toBytes) {j : Nat}
    (hj : j < 3) : WordAt d (p + BitVec.ofNat 64 (8 * j)) 8 (limbV a j).toNat :=
  wordAt_of_byteOfs fun c hc ↦ by
    have hc' : c < 8 := by simpa using hc
    have := h (8 * j + c) (by rw [eBytes_length]; omega)
    rw [add_add, this, List.getElem_map, List.getElem_range]
    have hg := eBytes a hj hc'
    rw [List.getElem?_eq_getElem (by rw [eBytes_length]; omega)] at hg
    exact congrArg some (Option.some.inj hg)

end

/-! ## A leaf's bytes -/

public section

variable [Kraken.Labels]

/-- A load of a word of a region from the region's memory. -/
theorem load_word {env : Env} {r o : Nat} {v : BitVec 64}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 v.toNat) : env.load r o 8 = v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The XOR of a half's word and `out`'s**: a leaf whose region `11` words at `48 stepOf q` are
the XOR of their old values and `out`'s row `q` (`xorOk`) holds their sum there. -/
theorem half_xor {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {base fb : BitVec 64} (h11 : env.regions[11]? = some (base, 3048))
    (h0 : env.regions[0]? = some (fb, fsz + 8)) (hS : xorOk S = true) {q : Nat} (hq : q < 64)
    {a b : E} (ha : BytesAt env.mem0 (base + BitVec.ofNat 64 (48 * stepOf q)) a.toBytes)
    (hb : BytesAt env.mem0 (fb + BitVec.ofNat 64 (144 + 24 * q)) b.toBytes) :
    BytesAt d.dmem (base + BitVec.ofNat 64 (48 * stepOf q)) (a + b).toBytes := by
  have hsq := ProverAsm.Model.KeccakGkr.stepOf_lt hq
  simp only [xorOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hS
  intro i hi
  rw [eBytes_length] at hi
  obtain ⟨j, c, hj, hc, rfl⟩ : ∃ j c, j < 3 ∧ c < 8 ∧ i = 8 * j + c :=
    ⟨i / 8, i % 8, by omega, by omega, by omega⟩
  have hw := hS.1 q hq j hj c hc
  have la : env.load 11 (48 * stepOf q + 8 * j) 8 = limbV a j := load_word (by
    rw [Env.base_eq h11, ← add_add]; exact limb_word ha hj)
  have lb : env.load 0 (144 + 24 * q + 8 * j) 8 = limbV b j := load_word (by
    rw [Env.base_eq h0, ← add_add]; exact limb_word hb hj)
  have hw' : findWrite 11 (48 * stepOf q + (8 * j + c)) S.mem = some (xorV q j, c) := by
    rw [← Nat.add_assoc]; exact hw
  have he := eBytes (a + b) hj hc
  rw [List.getElem?_eq_getElem (by rw [eBytes_length]; omega)] at he
  rw [add_add, hm.mem 11 base 3048 h11 _ (by omega)]
  unfold memByte
  rw [hw', he, limbV_add]
  show some (Sym.byteOf (BinOp.apply .xor .W64 (env.load 11 _ 8) (env.load 0 _ 8)) c) = _
  rw [la, lb]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- A byte of region `11` past an entry's half (`o % 48 ≥ 24`) the XORs leave alone. -/
theorem xor_other {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {base : BitVec 64} (h11 : env.regions[11]? = some (base, 3048)) (hS : xorOk S = true)
    {o : Nat} (ho : o < 3048) (h24 : 24 ≤ o % 48) :
    d.dmem.get? (base + BitVec.ofNat 64 o) = env.mem0.get? (base + BitVec.ofNat 64 o) := by
  simp only [xorOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hS
  rw [hm.mem 11 base 3048 h11 _ ho]
  unfold memByte
  have := hS.2 o ho
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rw [Option.isNone_iff_eq_none.mp (this.resolve_left (by omega))]

/-- **A leaf that writes no byte of `out`** keeps its rows. -/
theorem out_keep {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {fb : BitVec 64} (h0 : env.regions[0]? = some (fb, fsz + 8)) (hk : outKept S = true)
    {q : Nat} (hq : q < 64) {l : List UInt8} (hl : l.length = 24)
    (h : BytesAt env.mem0 (fb + BitVec.ofNat 64 (144 + 24 * q)) l) :
    BytesAt d.dmem (fb + BitVec.ofNat 64 (144 + 24 * q)) l := fun i hi ↦ by
  have hn := List.all_eq_true.mp hk (24 * q + i) (List.mem_range.mpr (by omega))
  rw [add_add, hm.mem 0 fb (fsz + 8) h0 _ (by simp only [fsz]; omega)]
  unfold memByte
  rw [show 144 + 24 * q + i = 144 + (24 * q + i) by omega, Option.isNone_iff_eq_none.mp hn,
    ← show 144 + 24 * q + i = 144 + (24 * q + i) by omega, ← add_add]
  exact h i hi

end

/-! ## The calls' returns -/

@[expose] public section

variable [Kraken.Labels]

/-- **At the block's XORs** (`c170`) for block `b` of group `G` of task `t`: `L115`'s facts with the
block's ghosts moved on (`56` the next block, `57` its first entry), region `11` the block's entries
from the group's table's half (`58`), `out` holding the group's fold. -/
def LX (x : Cx) (t G b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LT x t g ∧ g 51 = 8#64 ∧ g 52 = x.y.buf + BitVec.ofNat 64 (24576 * t) ∧
    g 53 = BitVec.ofNat 64 x.y.gs.length ∧ g 54 = g 52 + BitVec.ofNat 64 24576 ∧
    g 55 = BitVec.ofNat 64 (512 * t) ∧ G < x.y.gs.length ∧
    g 44 = BitVec.ofNat 64 (x.y.gs.getD G (0, [])).1 ∧ g 46 = x.y.sps.getD G 0 ∧
    g 47 = BitVec.ofNat 64 (x.y.gs.getD G (0, [])).2.length ∧ g 48 = BitVec.ofNat 64 (G + 1) ∧
    g 49 = x.y.fp + BitVec.ofNat 64 (56 * G) ∧ g 56 = BitVec.ofNat 64 (b + 1) ∧
    g 57 = g 52 + BitVec.ofNat 64 (3072 * (b + 1)) ∧
    g 58 = x.y.halfA (512 * t + 64 * b) (x.y.gs.getD G (0, [])).1 ∧ b < 8 ∧
    x.y.BufAt x.m0.dmem x.c.start t G b d.dmem ∧
    ∀ q < 64, BytesAt d.dmem (x.fb + BitVec.ofNat 64 (144 + 24 * q))
      (outE x G (512 * t + 64 * b) q).toBytes

end

public section

variable [Host] {x : Cx} {k : Nat}

namespace Cx

variable (hx : x.Ok)
include hx

/-- **A call's return to the join** (`c164`): `LR` kept, `out` untouched. -/
theorem ret_next {A : Cut2} {t G b : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    {S : SState} (hA : At2 k x.m0 fsz x.Out x.BufH A (PL x (LR x t G b)) g st)
    (hA0 : A.rs[0]? = some (17, fsz + 8)) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + c164.i)) (hok : edgeOkF 18 [] A c164 11 S limF = true)
    (hcov : (A.dirty ++ limF).all (covered [] [] A c164) = true) (hkeep : outKept S = true) :
    At2 k x.m0 fsz x.Out x.BufH c164 (PL x (LR x t G b)) (gOf [] (A.envAt k g st.data)) st' := by
  have hg : gOf [] (A.envAt k g st.data) = g := funext fun _ ↦ gOf_keep' fun _ h ↦ by cases h
  have h0 := region0 (k := k) hA0 hA.fixed (d := st.data)
  obtain ⟨-, hL, hout⟩ := hA.p
  refine next0 hx hA hA0 hm hpc hok (fun q hq ↦ by
    simp only [limF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩) hcov
    (by decide) (by decide) rfl rfl fun hb ↦ ?_
  rw [hg]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hbuf⟩ := hL
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, bufAt_congr hbuf hb⟩,
    fun q hq ↦ out_keep hm h0 hkeep hq (eBytes_length _) (hout q hq)⟩

theorem edge133 (hp : Placed code k) {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c133 (PL x (LR x t G b)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c164 (PL x (LR x t G b)) g' st') st :=
  At2.walk hp hA w133 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ ⟨_,
    ret_next hx hA rfl hm hpc ok_w133.1 ok_w133.2 out_kept.1⟩, trivial⟩

theorem edge142 (hp : Placed code k) {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c142 (PL x (LR x t G b)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c164 (PL x (LR x t G b)) g' st') st :=
  At2.walk hp hA w142 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ ⟨_,
    ret_next hx hA rfl hm hpc ok_w142.1 ok_w142.2 out_kept.2.1⟩, trivial⟩

theorem edge153 (hp : Placed code k) {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c153 (PL x (LR x t G b)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c164 (PL x (LR x t G b)) g' st') st :=
  At2.walk hp hA w153 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ ⟨_,
    ret_next hx hA rfl hm hpc ok_w153.1 ok_w153.2 out_kept.2.2.1⟩, trivial⟩

/-! ## The join to the XORs -/

/-- A byte of the buffer is data memory at the entry. -/
theorem buf_some {p : BitVec 64} (hp : x.Buf p) : (x.m0.dmem.get? p).isSome := by
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  exact buf_mapped hx j hj

/-- **A region `11` of the buffer is new at a cut** over `rsB` and it. -/
theorem freshBuf {B : Cut2} {j n : Nat} (hrs : B.rs = rsB ++ [(j, n)]) (hborn : B.born = [])
    {g : Nat → BitVec 64} (hf : Fixed x.m0 fsz g) (hv : VG x g) (hn : 0 < n)
    (hbuf : ∀ i < n, x.Buf (g j + BitVec.ofNat 64 i)) (hnw : NoWrap (g j) n) {d : MachineData}
    (hk : Kept x.m0.dmem d.dmem) : Fresh2 x.m0 d x.Out B g 11 := by
  intro r hr b n' hb
  have hreg := regionsJ hx hrs hf hv
  rw [hreg] at hb
  have hr11 : r = 11 := by
    have := (List.getElem?_eq_some_iff.mp hb).1
    simp only [List.length_append, List.length_singleton] at this
    have : x.regsB.length = 11 := rfl
    omega
  subst hr11
  rw [show (x.regsB ++ [(g j, n)])[11]? = some (g j, n) from rfl, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨fun i hi ↦ hk _ (buf_some hx (hbuf i hi)), hnw, fun r2 b2 n2 hne h2 _ ↦ ?_,
    fun _ i hi ↦ job_notOut hx (.inr (hbuf i hi)), fun h ↦ by rw [hborn] at h; cases h⟩
  have hlt := (List.getElem?_eq_some_iff.mp h2).1
  simp only [hreg, List.length_append, List.length_singleton] at hlt
  have : x.regsB.length = 11 := rfl
  rw [hreg, List.getElem?_append_left (by omega)] at h2
  have hpos : 0 < n2 := by
    rcases regsB_get h2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, h0, -⟩
    · decide
    · decide
    · exact h0
  refine apart_of_bytes hn hpos fun i hi hin ↦ ?_
  obtain ⟨i', hi', he⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hin
  have hb' : x.Buf (b2 + BitVec.ofNat 64 i) := he ▸ hbuf i' hi'
  rcases regsB_get h2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, -, hR⟩
  · exact hx.J _ (frame_scratch hx hi) (.inr hb')
  · exact (hx.offRt _ (.inl (.inr hb'))).2.1 "memset" (by simp [runtimeSyms]) i hi
      (ProverAsm.Witness.X64.Tramp.inRange_one.mpr rfl)
  · exact hx.bufR _ hb' (hR i hi)

/-- **From the join to the XORs** (`c164` to `c170`): the next block's ghosts, region `11` the
block's half entries. -/
theorem edge164 (hp : Placed code k) {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c164 (PL x (LR x t G b)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c170 (PL x (LX x t G b)) g' st') st := by
  obtain ⟨⟨hv, -, -⟩, ⟨⟨hst, htl, h50⟩, h51, h52, h53, h54, h55, hG, h44, h46, h47, h48, h49, h56,
    h57, hb8, hbuf⟩, hout⟩ := hA.p
  set tab := (x.y.gs.getD G (0, [])).1 with htab
  have hmemG : x.y.gs.getD G (0, []) ∈ x.y.gs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG]; exact List.getElem_mem hG
  have htab2 : tab < 2 := by
    have := stepGroups_table (ws := x.y.wts) (by rw [← hx.mem.gs]; exact hmemG)
    rw [hx.mem.wts] at this; exact this
  have hstart : 512 * t + 64 * b + 64 ≤ x.y.n := by
    have := stop_le hx
    have : 512 * x.c.stop ≤ x.y.n := by have := Nat.div_mul_le_self x.y.n 512; omega
    omega
  have hbn := buf_nw hx
  have hk : ∀ j, (∀ q ∈ σXor, q.1 ≠ j) → gOf σXor (c164.envAt k g st.data) j = g j :=
    fun j hj ↦ gOf_keep' hj
  have h58 : gOf σXor (c164.envAt k g st.data) 58 = x.y.halfA (512 * t + 64 * b) tab := by
    rw [gOf_given' (rfl : σXor.lookup 58 = _)]
    simp only [eval_add, eval_mul, eval_var, eval_lit]
    show g 57 + (g 44 + g 44 * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = _
    rw [h57, h52, h44, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, add_add, add_add]
    show x.y.buf + _ = x.y.buf + _
    congr 2
    omega
  have hv' : VG x (gOf σXor (c164.envAt k g st.data)) := vG_gOf (by decide) hv
  have hf' : Fixed x.m0 fsz (gOf σXor (c164.envAt k g st.data)) :=
    hA.fixed.of_low fun j hj ↦ gOf_keep' fun q hq h ↦ by
      simp only [σXor, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp at h <;> omega
  refine At2.walk hp hA w164 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_,
    next hx hA rfl hm hpc ok_w164.1 (fun q hq ↦ by
      simp only [limF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩) ok_w164.2
      (by decide) (freshBuf hx rfl rfl hf' hv' (by decide) (fun i hi ↦ ?_) ?_
        (hA.kept.trans (hm.kept_ro hA.wf))) (fun q hq ↦ by cases hq) rfl fun hb ↦ ?_⟩, trivial⟩
  · rw [h58, SumsLayout.halfA, add_add]
    exact inRange_of_lt _ (by omega)
  · rw [h58]
    unfold NoWrap
    rw [SumsLayout.halfA, toNat_add_ofNat _ _ (by omega)]
    omega
  · have h0 := region0 (k := k) (A := c164) rfl hA.fixed (d := st.data)
    refine ⟨⟨hst, htl, (hk 50 (by decide)).trans h50⟩, (hk 51 (by decide)).trans h51,
      (hk 52 (by decide)).trans h52, (hk 53 (by decide)).trans h53, ?_,
      (hk 55 (by decide)).trans h55, hG, (hk 44 (by decide)).trans h44,
      (hk 46 (by decide)).trans h46, (hk 47 (by decide)).trans h47, (hk 48 (by decide)).trans h48,
      (hk 49 (by decide)).trans h49, ?_, ?_, h58, hb8, bufAt_congr hbuf hb,
      fun q hq ↦ out_keep hm h0 out_kept.2.2.2 hq (eBytes_length _) (hout q hq)⟩
    · rw [hk 54 (by decide), hk 52 (by decide)]; exact h54
    · rw [gOf_given' (rfl : σXor.lookup 56 = _), eval_add, eval_var, eval_lit]
      show g 56 + _ = _
      rw [h56, ← BitVec.ofNat_add]
    · rw [gOf_given' (rfl : σXor.lookup 57 = _), eval_add, eval_var, eval_lit, hk 52 (by decide)]
      show BitVec.ofNat 64 3072 + g 57 = _
      rw [h57, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2

end Cx

end

end ProverX64V3Clmul.KeccakGkr.Prove.STramp
