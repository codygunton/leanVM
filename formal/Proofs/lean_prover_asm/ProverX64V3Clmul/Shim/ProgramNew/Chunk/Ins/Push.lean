module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.PushWalk
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Mem
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Loop

/-!
# A key's insert: the push

The key's entry found or made (`PG`), its `Vec<u16>` grows if full (`grow_one`), then takes the
word's index (`PB`), and the loop goes on (`H`):

- `PPG`, `PPA`, `PPB`: the loop's facts with the key counted, every `Vec` at most `w - 1 - loW cj`
  long, the key's entry (`EntryAt`); at `PA` its length in R14 and room in it; at `PB` its slot.
- `pb_step`: `PB` to `H`, the length one more.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-- **The key's entry**: node `n` of `ns` at `a`, its entry `i` `v`, its `Vec` at `e`. -/
def EntryAt (ns : List FNode) (a : BitVec 64) (i : Nat) (e : BitVec 64) (n : FNode)
    (v : Nat × Nat × Nat × Nat) : Prop :=
  n ∈ ns ∧ n.a = a ∧ n.vals[i]? = some v ∧ e = a + BitVec.ofNat 64 (96 + 24 * i)

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **At the key's entry** (`PG`): the loop's facts, `w` words consumed, the key counted; every
`Vec` at most `w - 1 - loW cj` long; the entry node `g 80`'s `g 79`th, its `Vec` at `g 85`. -/
def PPG (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns n v, PLoop rt r cj w ns g d ∧ loW cj < w ∧ VecsOk ns (w - 1 - loW cj) ∧
    EntryAt ns (g 80) (g 79).toNat (g 85) n v

/-- **The `Vec` with room** (`PA`): `PPG`'s, its length `g 86`, below its capacity. -/
def PPA (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns n v, PLoop rt r cj w ns g d ∧ loW cj < w ∧ VecsOk ns (w - 1 - loW cj) ∧
    EntryAt ns (g 80) (g 79).toNat (g 85) n v ∧ (g 86).toNat = v.2.2.2 ∧ v.2.2.2 < v.2.1

/-- **The push** (`PB`): `PPA`'s, the slot `g 87` past the `Vec`'s elements. -/
def PPB (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns n v, PLoop rt r cj w ns g d ∧ loW cj < w ∧ VecsOk ns (w - 1 - loW cj) ∧
    EntryAt ns (g 80) (g 79).toNat (g 85) n v ∧ (g 86).toNat = v.2.2.2 ∧ v.2.2.2 < v.2.1 ∧
    g 87 = BitVec.ofNat 64 (v.2.2.1 + 2 * v.2.2.2)

end

/-! ## The function's blocks -/

/-- A byte `lo` to `hi` past `o` in a block that ends below `2^64`. -/
theorem addr_in {b a : BitVec 64} {o lo hi N : Nat} (hN : b.toNat + N < 2 ^ 64) (ho : o + hi ≤ N)
    (h1 : (b + BitVec.ofNat 64 o).toNat + lo ≤ a.toNat)
    (h2 : a.toNat < (b + BitVec.ofNat 64 o).toNat + hi) :
    ∃ t, o + lo ≤ t ∧ t < o + hi ∧ a = b + BitVec.ofNat 64 t := by
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  obtain ⟨t, ht, rfl⟩ := addr_of_range (b := b) (a := a) (n := N) (by omega) (by omega)
  have : (b + BitVec.ofNat 64 t).toNat = b.toNat + t := toNat_add_ofNat _ _ (by omega)
  exact ⟨t, by omega, by omega, rfl⟩

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData}

/-- A block the function holds: live, data memory, ending below `2^64`, each byte the runtime's at
the entry or not data memory then. -/
theorem nb_block {nb : List HeapBlock} {d : MachineData} (h : RtIn Tb rt σ0 m0 nb d) {x : HeapBlock}
    (hx : x ∈ nb) : ∃ σ : RtState, x ∈ σ.live ∧ Mapped d.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧
      x.1.toNat + x.2 < 2 ^ 64 ∧ 0 < x.2 ∧
      ∀ i < x.2, σ0.own (x.1 + BitVec.ofNat 64 i) ∨ Unm m0 (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, σ, hrt, -, -, -, ⟨-, how⟩, -, -⟩ := h
  obtain ⟨hpos, hl, hb⟩ := how x hx
  obtain ⟨hmap, hnw, -, -, -, hlt⟩ := hrt.2.1.1.2.2 x hl
  exact ⟨σ, hl, hmap, hnw, hlt, hpos, hb⟩

end

theorem mem_nb_flat {s : HeapBlock} {bc : List HeapBlock} {ns : List FNode} {x : HeapBlock}
    (h : x ∈ flatBlocks ns) : x ∈ s :: bc ++ flatBlocks ns :=
  List.mem_cons_of_mem _ (List.mem_append_right _ h)

theorem node_mem_flat {ns : List FNode} {n : FNode} (hn : n ∈ ns) : (n.a, n.size) ∈ flatBlocks ns :=
  List.mem_flatMap.mpr ⟨n, hn, List.mem_cons_self⟩

theorem vec_mem_flat {ns : List FNode} {n : FNode} (hn : n ∈ ns) {i : Nat}
    {v : Nat × Nat × Nat × Nat} (hv : n.vals[i]? = some v) (hc : v.2.1 ≠ 0) :
    (BitVec.ofNat 64 v.2.2.1, 2 * v.2.1) ∈ flatBlocks ns := by
  refine List.mem_flatMap.mpr ⟨n, hn, List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨v, List.mem_of_getElem? hv, ?_⟩)⟩
  simp [vecBlock, hc]

/-- The node's blocks are distinct from the function's others, and from each other. -/
theorem nb_nodup_parts {s : HeapBlock} {bc : List HeapBlock} {ns : List FNode}
    (hnd : (s :: bc ++ flatBlocks ns).Nodup) :
    (∀ b ∈ s :: bc, ∀ x ∈ flatBlocks ns, b ≠ x) ∧ (flatBlocks ns).Nodup :=
  ⟨(List.nodup_append.mp hnd).2.2, (List.nodup_append.mp hnd).2.1⟩

/-! ## The push -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **`PB` to `H`**: the slot takes the word's index, the length one more. -/
theorem pb_step (hr : r.Ok rt S) {cj w : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S PB (PPB rt r cj w) g st) :
    Eventually (step1 Host.exe) (r.In S H (PH rt r cj w)) st := by
  obtain ⟨ns, n, v, hP, hlo, hvo, ⟨hn, hna, hv, h85⟩, h86, hlc, h87⟩ := hA.p
  have hP0 := hP
  obtain ⟨hb, hcj, h67, h72, hloW, hhiW, h74, hmap, hlen, hvo'⟩ := hP0
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hrt0 := hrt
  obtain ⟨-, σ, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -⟩ := hrt0
  generalize hi : (g 79).toNat = i at hv h85
  have hil : i < n.vals.length := (List.getElem?_eq_some_iff.mp hv).1
  have hvi : n.vals[i] = v := (List.getElem?_eq_some_iff.mp hv).2
  -- the node
  obtain ⟨hl, hat, he⟩ : Links ns (g 69) (g 70).toNat ∧ (∀ m ∈ ns, m.At st.data.dmem) ∧
      entries ns = (g 71).toNat := by
    rcases hmap with ⟨-, rfl, -⟩ | h
    · cases hn
    · exact h
  have hnat := hat n hn
  have hi11 : i < 11 := by have := hnat.1; omega
  have hsz : 368 ≤ n.size := by unfold FNode.size; split <;> omega
  obtain ⟨-, -, a3, -, -, hcap63⟩ := hnat.2.2.2.2.1 i hil
  rw [hvi] at a3 hcap63
  have hp64 : v.2.2.1 < 2 ^ 64 := a3.1
  have hc0 : v.2.1 ≠ 0 := by omega
  set xn : HeapBlock := (n.a, n.size) with hxn
  set xv : HeapBlock := (BitVec.ofNat 64 v.2.2.1, 2 * v.2.1) with hxv
  have exn2 : xn.2 = n.size := rfl
  have exv2 : xv.2 = 2 * v.2.1 := rfl
  have hxnF : xn ∈ flatBlocks ns := node_mem_flat hn
  have hxvF : xv ∈ flatBlocks ns := vec_mem_flat hn hv hc0
  have hxnL := (how xn (mem_nb_flat hxnF)).2.1
  have hxvL := (how xv (mem_nb_flat hxvF)).2.1
  obtain ⟨-, hxnW, -, -, -, hxnlt⟩ := hrtσ.2.1.1.2.2 xn hxnL
  obtain ⟨-, hxvW, -, -, -, hxvlt⟩ := hrtσ.2.1.1.2.2 xv hxvL
  have hnlt : n.a.toNat + n.size < 2 ^ 64 := hxnlt
  have hnown' : ∀ t < xn.2, r.σ0.own (n.a + BitVec.ofNat 64 t) ∨ Unm r.m0 (n.a + BitVec.ofNat 64 t) :=
    (how xn (mem_nb_flat hxnF)).2.2
  have hvown' : ∀ t < xv.2, r.σ0.own (xv.1 + BitVec.ofNat 64 t) ∨ Unm r.m0 (xv.1 + BitVec.ofNat 64 t) :=
    (how xv (mem_nb_flat hxvF)).2.2
  have hxv1 : xv.1.toNat = v.2.2.1 := by
    show (BitVec.ofNat 64 v.2.2.1).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
  -- the node's block is not the buffer's
  have hne : xn ≠ xv := by
    obtain ⟨rest, hperm, -, -⟩ := flatBlocks_setN_perm (n' := n) hl.nodup hn rfl
    have hnd' := hperm.nodup_iff.mp (nb_nodup_parts hnd).2
    have hnb := (List.nodup_cons.mp (List.nodup_append.mp hnd').1).1
    intro h
    refine hnb ?_
    rw [show (n.a, n.size) = xv from h]
    exact List.mem_flatMap.mpr ⟨v, List.mem_of_getElem? hv, by simp [vecBlock, hc0, hxv]⟩
  have hap := ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 hxnL hxvL hne
  have hb11 : (PB.envAt r.k g st.data).regions[11]? = some (g 85, 24) := rfl
  have hb12 : (PB.envAt r.k g st.data).regions[12]? = some (g 87, 2) := rfl
  have h87' : g 87 = xv.1 + BitVec.ofNat 64 (2 * v.2.2.2) := by rw [h87, BitVec.ofNat_add]
  -- the push's bytes: the length's in the node, the slot in the buffer
  have hcls : ∀ a, InLim (PB.envAt r.k g st.data) limB a →
      (∃ t, 112 + 24 * i ≤ t ∧ t < 120 + 24 * i ∧ a = n.a + BitVec.ofNat 64 t) ∨
        ∃ t < xv.2, a = xv.1 + BitVec.ofNat 64 t := by
    intro a ⟨q, hq, b, sz, hbq, h1, h2⟩
    simp only [limB, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hb11, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      rw [h85, ← hna] at h1 h2
      obtain ⟨t, ht1, ht2, rfl⟩ := addr_in (N := n.size) hxnlt (o := 96 + 24 * i) (lo := 16)
        (hi := 24) (by omega) h1 h2
      exact .inl ⟨t, by omega, by omega, rfl⟩
    · rw [hb12, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      rw [h87'] at h1 h2
      obtain ⟨t, ht1, ht2, rfl⟩ := addr_in (N := xv.2) hxvlt (o := 2 * v.2.2.2) (lo := 0)
        (hi := 2) (by show _ ≤ 2 * v.2.1; omega) h1 h2
      exact .inr ⟨t, by show t < 2 * v.2.1; omega, rfl⟩
  have hinW : ∀ a, InLim (PB.envAt r.k g st.data) limB a → InRegions [xn, xv] a := by
    intro a h
    rcases hcls a h with ⟨t, -, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact ⟨xn, List.mem_cons_self, ProverAsm.Bus.X64.BTree.inRange_off (by omega) (by omega)⟩
    · exact ⟨xv, by simp, ProverAsm.Bus.X64.BTree.inRange_off ht (by omega)⟩
  -- a byte of the node outside the entry's `Vec` is not the push's
  have hout : ∀ t < n.size, (t < 96 + 24 * i ∨ 120 + 24 * i ≤ t) →
      ¬InLim (PB.envAt r.k g st.data) limB (n.a + BitVec.ofNat 64 t) := by
    intro t ht htw h
    rcases hcls _ h with ⟨t', h1, h2, he⟩ | ⟨t', ht', he⟩
    · have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
    · exact not_inRange_of_apart hxnW hxvW hap ht
        (by rw [he]; exact ProverAsm.Bus.X64.BTree.inRange_off ht' (by omega))
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wPB ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' hlf => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hlf
  have hso : SameOutside st.data.dmem st'.data.dmem (InLim (PB.envAt r.k g st.data) limB) :=
    hm.sameOutside_within hA.wf ww_B
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hagN : ∀ t < n.size, (t < 96 + 24 * i ∨ 120 + 24 * i ≤ t) →
      st'.data.dmem.get? (n.a + BitVec.ofNat 64 t) = st.data.dmem.get? (n.a + BitVec.ofNat 64 t) :=
    fun t ht htw => hso _ (hout t ht htw)
  -- the entry's `Vec` after the push
  have hcap' : UsizeAt st'.data.dmem (off n.a (96 + 24 * i)) v.2.1 := by
    obtain ⟨-, a2, -, -, -, -⟩ := hnat.2.2.2.2.1 i hil
    rw [hvi] at a2
    exact usize_win a2 fun t h1 h2 => hso _ fun h => by
      rcases hcls _ h with ⟨t', h1', h2', he⟩ | ⟨t', ht', he⟩
      · have := congrArg BitVec.toNat he
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
        omega
      · exact not_inRange_of_apart hxnW hxvW hap (i := t) (by omega)
          (by rw [he]; exact ProverAsm.Bus.X64.BTree.inRange_off ht' (by omega))
  have hptr' : UsizeAt st'.data.dmem (off n.a (104 + 24 * i)) v.2.2.1 :=
    usize_win a3 fun t h1 h2 => hso _ fun h => by
      rcases hcls _ h with ⟨t', h1', h2', he⟩ | ⟨t', ht', he⟩
      · have := congrArg BitVec.toNat he
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
        omega
      · exact not_inRange_of_apart hxnW hxvW hap (i := t) (by omega)
          (by rw [he]; exact ProverAsm.Bus.X64.BTree.inRange_off ht' (by omega))
  have hlen' : UsizeAt st'.data.dmem (off n.a (112 + 24 * i)) (v.2.2.2 + 1) := by
    have := ProverAsm.Bus.X64.usizeAt_of_bytes
      (ProverAsm.Bus.X64.word_at hm hb11 (off := 16) (by omega) wB_len)
    have hv1 : ((Sym.bin .add .W64 (.var 86) (.lit 1)).eval (PB.envAt r.k g st.data)).toNat =
        v.2.2.2 + 1 := by
      show (BinOp.apply .add .W64 (g 86) (BitVec.ofNat 64 1)).toNat = _
      rw [add64, BitVec.toNat_add, h86, BitVec.toNat_ofNat]
      omega
    rw [hv1, h85, ← hna, Repr.addr_add] at this
    simpa only [off, Nat.add_assoc, show 96 + 24 * i + 16 = 112 + 24 * i by omega] using this
  set n' := n.setVal i (n.vals[i].1, v.2.1, v.2.2.1, v.2.2.2 + 1) with hn'
  have hn'At : n'.At st'.data.dmem := by
    rw [hn']
    exact hnat.setEntry hil hagN hcap' hptr' hlen' (by omega) (by omega)
  have hblk : n'.blocks = n.blocks :=
    blocks_setVal_same n i hil _ ⟨by rw [hvi], by rw [hvi]⟩
  have hflat : flatBlocks (setN ns n') = flatBlocks ns := flatBlocks_setN_eq hl.nodup hn rfl hblk
  -- the function's blocks
  have hW : ∀ x ∈ [xn, xv], x ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ flatBlocks ns := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact mem_nb_flat hxnF
    · exact mem_nb_flat hxvF
  have hrt' := Coll.RtIn.write hr.2 hrt hso hk hm.df fun a h => .inr (by
    obtain ⟨x, hx, hin⟩ := hinW a h
    exact ⟨x, hW x hx, hin⟩)
  have hagB : AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) st.data.dmem st'.data.dmem := by
    intro b hb' t ht
    refine agree_other hr.2 hrt hW hso (fun a h => .inr (hinW a h)) (b := b)
      (List.mem_append_left _ hb') (fun hbW => ?_) b List.mem_cons_self t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbW
    rcases hbW with rfl | rfl
    · exact (nb_nodup_parts hnd).1 _ hb' _ hxnF rfl
    · exact (nb_nodup_parts hnd).1 _ hb' _ hxvF rfl
  have hbk' : BlkG rt r cj (flatBlocks (setN ns n')) g st'.data :=
    blkG_of hb hagB (by rw [hflat]; exact hrt')
  -- the map
  have hmap' : MapAt st'.data.dmem (g 69) (g 70).toNat (g 71).toNat (setN ns n') := by
    refine MapAt.setN (.inr ⟨hl, hat, he⟩) hn (sameLinks_setVal _ _ _) hn'At (fun m hm hma => ?_)
      (by simp [FNode.setVal])
    obtain ⟨rest, hperm, -, hrest⟩ := flatBlocks_setN_perm (n' := n) hl.nodup hn rfl
    have hmR := hrest m hm hma (m.a, m.size) List.mem_cons_self
    have hnd' := hperm.nodup_iff.mp (nb_nodup_parts hnd).2
    refine agree_other hr.2 hrt hW hso (fun a h => .inr (hinW a h))
      (mem_nb_flat (node_mem_flat hm)) fun hbW => ?_
    have hnb : (m.a, m.size) ∈ n.blocks := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbW
      rcases hbW with h | h
      · rw [h]; exact List.mem_cons_self
      · rw [h]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, List.mem_of_getElem? hv,
          by simp [vecBlock, hc0, hxv]⟩)
    exact (List.nodup_append.mp hnd').2.2 _ hnb _ hmR rfl
  -- the `Vec`s' lengths
  have hvo2 : VecsOk (setN ns n') (w - loW cj) := by
    intro m hm x hx
    rcases mem_setN hm with rfl | ⟨hm, -⟩
    · simp only [hn', FNode.setVal] at hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_set] at hj
      rw [List.getElem_set]
      split
      · obtain ⟨h1, h2⟩ := hvo n hn v (List.mem_of_getElem? hv)
        exact ⟨by simp only; omega, h2⟩
      · exact (hvo n hn _ (List.getElem_mem _)).imp (by omega) id
    · exact (hvo m hm x hx).imp (by omega) id
  refine .done _ ⟨_, hA.next (B := H) hm hpc (σ := []) (p := 11) (lim := limB) ok_BH
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq) (fun a h => ?_)
    ⟨setN ns n', ploop_ghosts (g := g) (fun j _ => Coll.gOf_none rfl)
      ⟨hbk', hcj, h67, h72, hloW, hhiW, h74, hmap', hlen, hvo2⟩⟩⟩
  rcases h with h | h
  · rcases inLim_append.mp h with h | h
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) cov_BH h)
    · refine .inr ?_
      rcases hcls a h with ⟨t, -, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact hnown' t (by omega)
      · exact hvown' t ht
  · exact .inr h

omit [Host] in
/-- A base region has bytes. -/
theorem base_pos {c : Cut2} (hc : Coll.BaseOk c = true) {g : Nat → BitVec 64} {r : Nat} (hr : r < 11)
    {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) : 0 < n := by
  simp only [Coll.BaseOk, Bool.and_eq_true, beq_iff_eq] at hc
  have hrs' : c.rs[r]? = baseRs[r]? := by rw [← hc.1, List.getElem?_take_of_lt hr]
  rw [Cut.regions_get, hrs'] at hb
  revert hb
  generalize hq : baseRs[r]? = q
  intro hb
  cases q with
  | none => cases hb
  | some q =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    rw [← hb.2]
    exact Coll.baseRs_pos r hr q hq

/-- **`PA` is `PB`**: the slot, past the `Vec`'s elements in its buffer, a new region. -/
theorem pa_pb (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S PA (PPA rt r cj w) g st) :
    r.At S PB (PPB rt r cj w) (gOf σAB (PA.envAt r.k g st.data)) st := by
  obtain ⟨ns, n, v, hP, hlo, hvo, ⟨hn, hna, hv, h85⟩, h86, hlc⟩ := hA.p
  have hP0 := hP
  obtain ⟨hb, -, -, -, -, -, -, hmap, -, -⟩ := hP0
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hrt0 := hrt
  obtain ⟨-, σ, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -⟩ := hrt0
  generalize hi : (g 79).toNat = i at hv h85
  have hil : i < n.vals.length := (List.getElem?_eq_some_iff.mp hv).1
  have hvi : n.vals[i] = v := (List.getElem?_eq_some_iff.mp hv).2
  obtain ⟨hl, hat, -⟩ : Links ns (g 69) (g 70).toNat ∧ (∀ m ∈ ns, m.At st.data.dmem) ∧
      entries ns = (g 71).toNat := by
    rcases hmap with ⟨-, rfl, -⟩ | h
    · cases hn
    · exact h
  have hnat := hat n hn
  have hi11 : i < 11 := by have := hnat.1; omega
  have hsz : 368 ≤ n.size := by unfold FNode.size; split <;> omega
  obtain ⟨-, -, a3, -, -, -⟩ := hnat.2.2.2.2.1 i hil
  rw [hvi] at a3
  have hp64 : v.2.2.1 < 2 ^ 64 := a3.1
  have hc0 : v.2.1 ≠ 0 := by omega
  set xn : HeapBlock := (n.a, n.size) with hxn
  set xv : HeapBlock := (BitVec.ofNat 64 v.2.2.1, 2 * v.2.1) with hxv
  have hxnF : xn ∈ flatBlocks ns := node_mem_flat hn
  have hxvF : xv ∈ flatBlocks ns := vec_mem_flat hn hv hc0
  have hxnL := (how xn (mem_nb_flat hxnF)).2.1
  have hxvL := (how xv (mem_nb_flat hxvF)).2.1
  obtain ⟨-, hxnW, -, -, -, hxnlt⟩ := hrtσ.2.1.1.2.2 xn hxnL
  obtain ⟨hxvM, hxvW, -, -, -, hxvlt⟩ := hrtσ.2.1.1.2.2 xv hxvL
  have hnlt : n.a.toNat + n.size < 2 ^ 64 := hxnlt
  have hvlt : xv.1.toNat + 2 * v.2.1 < 2 ^ 64 := hxvlt
  have hne : xn ≠ xv := by
    obtain ⟨rest, hperm, -, -⟩ := flatBlocks_setN_perm (n' := n) hl.nodup hn rfl
    have hnd' := hperm.nodup_iff.mp (nb_nodup_parts hnd).2
    have hnb := (List.nodup_cons.mp (List.nodup_append.mp hnd').1).1
    intro h
    refine hnb ?_
    rw [show (n.a, n.size) = xv from h]
    exact List.mem_flatMap.mpr ⟨v, List.mem_of_getElem? hv, by simp [vecBlock, hc0, hxv]⟩
  have hap := ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 hxnL hxvL hne
  -- the slot
  let env := PA.envAt r.k g st.data
  have hb11 : env.regions[11]? = some (g 85, 24) := rfl
  have hptr : env.load 11 8 8 = BitVec.ofNat 64 v.2.2.1 := by
    refine load_usize hb11 ?_
    rw [h85, ← hna, Repr.addr_add, show 96 + 24 * i + 8 = 104 + 24 * i by omega]
    exact a3
  have h86' : g 86 = BitVec.ofNat 64 v.2.2.2 := by
    apply BitVec.eq_of_toNat_eq
    rw [h86, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h87 : gOf σAB env 87 = xv.1 + BitVec.ofNat 64 (2 * v.2.2.2) := by
    show BinOp.apply .add .W64 (env.load 11 8 8)
      (BinOp.apply .mul .W64 (g 86) (BitVec.ofNat 64 2)) = _
    rw [add64, mul64, hptr, h86', ← BitVec.ofNat_mul, Nat.mul_comm]
  have hslot : ∀ t < 2, gOf σAB env 87 + BitVec.ofNat 64 t =
      xv.1 + BitVec.ofNat 64 (2 * v.2.2.2 + t) := fun t _ => by rw [h87, Repr.addr_add]
  have hbase : ∀ j < 11, (PB.regions (gOf σAB env))[j]? = (PA.regions g)[j]? := by
    intro j hj
    interval_cases j <;> rfl
  refine hA.next (B := PB) hA.m hA.pc (σ := σAB) (p := 12) (lim := []) ok_AB ?_ ?_
    (fun q hq => by cases hq) (fun a h => ?_) ?_
  · -- the slot is new
    intro r' hr' b sz hbr
    have hr12 : r' = 12 := by
      have := regions_lt (B := PB.toCut) hbr
      have h13 : PB.rs.length = 13 := rfl
      omega
    subst hr12
    rw [show (PB.regions (gOf σAB env))[12]? = some (gOf σAB env 87, 2) from rfl,
      Option.some.injEq, Prod.mk.injEq] at hbr
    obtain ⟨rfl, rfl⟩ := hbr
    refine ⟨fun t ht => by rw [hslot t ht]; exact hxvM _ (by show _ < 2 * v.2.1; omega),
      by unfold NoWrap; rw [h87, toNat_add_ofNat _ _ (by omega)]; omega,
      fun r2 b2 n2 hne2 hb2 _ => ?_, fun h => absurd (by decide) h, fun _ t ht => ?_⟩
    · have hr2 : r2 < 12 := by
        have := regions_lt (B := PB.toCut) hb2
        have h13 : PB.rs.length = 13 := rfl
        omega
      rw [h87]
      rcases Nat.lt_or_ge r2 11 with h11 | h11
      · rw [hbase r2 h11] at hb2
        exact Coll.apart_sub (Coll.apart_base hr.2 hS hA rfl hrt (mem_nb_flat hxvF) h11 hb2
          (hA.wf.noWrap r2 b2 n2 hb2) (base_pos rfl h11 hb2)) (by show _ ≤ 2 * v.2.1; omega) hxvlt
      · obtain rfl : r2 = 11 := by omega
        rw [show (PB.regions (gOf σAB env))[11]? = some (g 85, 24) from rfl, Option.some.injEq,
          Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        rw [h85, ← hna]
        have h1 := Coll.apart_sub (ProverAsm.Bus.X64.BTree.apart_symm hap) (o := 2 * v.2.2.2)
          (n := 2) (by show _ ≤ 2 * v.2.1; omega) hxvlt
        have h2 := Coll.apart_sub (ProverAsm.Bus.X64.BTree.apart_symm h1) (o := 96 + 24 * i)
          (n := 24) (by show _ ≤ n.size; omega) hxnlt
        exact ProverAsm.Bus.X64.BTree.apart_symm h2
    · rw [hslot t ht]
      rcases (how xv (mem_nb_flat hxvF)).2.2 (2 * v.2.2.2 + t) (by show _ < 2 * v.2.1; omega)
        with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)
  · -- the aliases
    intro q hq
    change q ∈ [(entS, 11, (-96 : Int)), (slotS, 12, 0)] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hA.m.aliases entS 11 (-96) rfl
    · show slotS.eval env = gOf σAB env 87 + BitVec.ofInt 64 0
      exact (BitVec.add_zero _).symm
  · rcases h with h | h
    · rw [List.append_nil] at h
      exact .inl (covered_all (ex := []) (fun _ _ => rfl) cov_AB h)
    · exact .inr h
  · refine ⟨ns, n, v, ploop_ghosts (g := g) (fun j hj => Coll.gOf_none (by
      simp only [loopGhosts, blkGhosts, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> rfl)) hP, hlo, hvo, ⟨hn, ?_, ?_, ?_⟩,
      by rw [show gOf σAB env 86 = g 86 from rfl]; exact h86, hlc, ?_⟩
    · rw [show gOf σAB env 80 = g 80 from rfl]; exact hna
    · rw [show gOf σAB env 79 = g 79 from rfl, hi]; exact hv
    · rw [show gOf σAB env 85 = g 85 from rfl, show gOf σAB env 80 = g 80 from rfl,
        show gOf σAB env 79 = g 79 from rfl, hi]
      exact h85
    · rw [show gOf σAB env 87 = _ from h87, BitVec.ofNat_add]

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
