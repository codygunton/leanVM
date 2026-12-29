module

public import ProverAsm.Layout.X64.Build.Sources.Step
import ProverAsm.Heavy

/-!
# `block_kappa_sources` inlined into `cpu::prove_execution`: a list's extension

The code extends each of the three lists in the same way: it compares the free room with the number `n` of new entries,
calls `do_reserve_and_handle` when there is less, and then writes the entries. `Ext` names the cuts of one extension,
`Ext.ok` is what the kernel checks of its walks, and `ext_run` is the result: the list has `n` more entries `(op, 0)`,
or the run is at the stop of a failed allocation.
-/

namespace ProverAsm.Layout.X64.Sources

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HeapRun
open ProverAsm.Statement.RawVec ProverAsm.Statement.TranscriptTier (VecHdr InRegions)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- **An extension** of the list `j`, with `a` entries, by `n` entries `(op, 0)`: the cut before the comparison, the
ones after it with and without room, the ones after the call without and with the new block's region, the one after the
writes; `ix` is the list's region, `hdr` its header in region 0. -/
structure Ext where
  j : Fin 3
  a : Nat
  n : Nat
  op : Nat
  hdr : Nat
  ix : Nat
  src : Cut2
  yes : Cut2
  res : Cut2
  ret : Cut2
  got : Cut2
  nxt : Cut2

namespace Ext

variable (X : Ext)

/-- The free room of the list. -/
def spare : Sym :=
  if X.a = 0 then .var (30 + 2 * X.j) else .bin .sub .W64 (.var (30 + 2 * X.j)) (.lit X.a)

/-- There is less room than `n`. -/
def full : SBool := .and (.not (.cmp .ult .W64 (.lit X.n) X.spare)) (.not (.cmp .eq .W64 (.lit X.n) X.spare))

/-- The new entries' words. -/
def news : List Nat := (List.replicate X.n [X.op, 0]).flatten

/-- The ranges that the walk to `nxt` writes. -/
def lim : List (Nat × Nat × Nat) := limF site ++ [(X.ix, 16 * X.a, 16 * (X.a + X.n))]

/-- The ghosts that stay. -/
def js : List Nat := gs0 ++ gsT

/-- A leaf after the writes. -/
def fillOk (A : Cut2) : Bool := A.rs[X.ix]? == some (31 + 2 * X.j, 16 * (X.a + X.n)) && walkOk A fun lf =>
  lf.stop == .at X.nxt.i && writesWithin lf.S X.lim && edgeC [] A X.nxt lf.S X.lim js &&
    (List.range (16 * X.n)).all fun i =>
      findWrite X.ix (16 * X.a + i) lf.S.mem == some (.lit (X.news.getD (i / 8) 0), i % 8)

/-- **What the kernel checks of an extension.** `bad` is a branch that is not taken. -/
def ok (bad : List (SBool × Bool)) : Bool :=
  (walkOk X.src fun lf => bad.any lf.conds.contains ||
    lf.stop == .at X.yes.i && lf.conds.contains (X.full, false) && writesWithin lf.S (limF site) &&
      edgeC [] X.src X.yes lf.S (limF site) js ||
    lf.stop == .at X.res.i && lf.conds.contains (X.full, true) && writesWithin lf.S (limF site) &&
      edgeC (if X.a = 0 then [] else [(31 + 2 * X.j, .ptr X.ix 0)]) X.src X.res lf.S (limF site) js) &&
  (walkOk X.res fun lf => lf.stop == .call ProverAsm.Runtime.X64.ReserveVerifier.reserveSym X.ret.i &&
    lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.ptr 0 X.hdr) &&
    lf.S.reg .rsi == some (.lit X.a) && lf.S.reg .rdx == some (.lit X.n) && lf.S.reg .rcx == some (.lit 16) &&
    (List.range 8).all (fun i =>
      findWrite 0 (X.hdr + i) (lf.S.mem ++ lf.S.known) == some (.var (30 + 2 * X.j), i) &&
      findWrite 0 (X.hdr + 8 + i) (lf.S.mem ++ lf.S.known) == some (.var (31 + 2 * X.j), i)) &&
    writesWithin lf.S (limF site) &&
    callOk2 [] [] [(0, X.hdr, 30 + 2 * X.j), (0, X.hdr + 8, 31 + 2 * X.j)] X.res X.ret X.ret.rs.length lf.S
      (limF site) [(0, X.hdr, X.hdr + 16)] []) &&
  edgeC [] X.ret X.got X.ret.S [] js && X.ret.i == X.got.i && X.ret.S.mem.isEmpty && X.fillOk X.yes && X.fillOk X.got

end Ext

/-! ## Values -/

theorem full_eval [Kraken.Labels] {X : Ext} {env : Env} {c : BitVec 64} (hc : env.vars (30 + 2 * X.j) = c)
    (ha : X.a ≤ c.toNat) (hn : X.n < 2 ^ 63) : X.full.eval env = decide (c.toNat - X.a < X.n) := by
  have h1 := c.isLt
  have hs : X.spare.eval env = BitVec.ofNat 64 (c.toNat - X.a) := by
    unfold Ext.spare
    split
    · rename_i h0
      show env.vars _ = _
      rw [hc, h0, Nat.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · show ext .W64 (low .W64 (env.vars _) - low .W64 (BitVec.ofNat 64 X.a)) = _
      rw [low_W64, low_W64, ext_W64, hc]
      apply BitVec.eq_of_toNat_eq
      show (c - BitVec.ofNat 64 X.a).toNat = _
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  show (!(BitVec.ult (low .W64 (BitVec.ofNat 64 X.n)) (low .W64 (X.spare.eval env))) &&
    !(low .W64 (BitVec.ofNat 64 X.n) == low .W64 (X.spare.eval env))) = _
  rw [low_W64, low_W64, hs]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
    decide_eq_true_eq]
  have e1 : (BitVec.ofNat 64 X.n).toNat = X.n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (BitVec.ofNat 64 (c.toNat - X.a)).toNat = c.toNat - X.a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [← BitVec.toNat_inj, e1, e2]
  omega

/-- The new words. -/
def newW (X : Ext) : List (BitVec 64) := X.news.map (BitVec.ofNat 64)

theorem newW_length (X : Ext) : (newW X).length = 2 * X.n := by
  simp [newW, Ext.news, Nat.mul_comm]

/-! ## The heap across the writes -/

section
variable [Host] {E : Ctx} {X : Ext} {A : Cut2} {L : Lists} {R : List Blk} {V : List (Nat × BitVec 64)}
  {g : Nat → BitVec 64} {σ : RtState} {st st' : MachineState} {rsA : List (Nat × Nat)} {Sy : SState}

/-- The list `j` with the new entries. -/
def Lists.ext (L : Lists) (j : Fin 3) (ws : List (BitVec 64)) : Lists :=
  fun i => if i = j then ⟨(L j).h, (L j).ws ++ ws⟩ else L i

theorem ext_h (L : Lists) (j : Fin 3) (ws : List (BitVec 64)) (i : Fin 3) : (L.ext j ws i).h = (L i).h := by
  unfold Lists.ext
  split
  · rename_i h
    rw [h]
  · rfl

theorem ext_blks (L : Lists) (j : Fin 3) (ws : List (BitVec 64)) : blks (L.ext j ws) = blks L := by
  unfold blks
  congr 1
  funext i
  unfold Lst.blk
  rw [ext_h]

/-- **The run across the writes of the new entries.** -/
theorem fill_run (h : Sta E A L R V g σ st) (hA : site.IsCut A rsA)
    (hrs : A.rs[X.ix]? = some (31 + 2 * X.j, 16 * (X.a + X.n)))
    (hm : Match (A.envAt E.k g st.data) Sy st'.data) (hw : writesWithin Sy X.lim = true)
    (hb : ∀ i < 16 * X.n, findWrite X.ix (16 * X.a + i) Sy.mem = some (.lit (X.news.getD (i / 8) 0), i % 8))
    (hlen : (L X.j).ws.length = 2 * X.a) (hcap : X.a + X.n ≤ (L X.j).h.cap.toNat) (hn : 0 < X.n) :
    Run site E.rt E.S E.σ0 E.m0 [] (blks (L.ext X.j (newW X)) ++ R) (txts (L.ext X.j (newW X)) ++ txtR E.dT R) σ
      st'.data := by
  have hp := (Sta.ptr h.vals X.j).2
  have hreg : (A.envAt E.k g st.data).regions[X.ix]? = some ((L X.j).h.ptr, 16 * (X.a + X.n)) := by
    show (A.regions g)[X.ix]? = _
    rw [Cut.regions_get, hrs, Option.map_some, hp]
  have hblk : (L X.j).blk = [((L X.j).h.ptr, 16 * (L X.j).h.cap.toNat)] := blk_mem (by omega)
  have hbn : ((L X.j).h.ptr, 16 * (L X.j).h.cap.toNat) ∈ blks L ++ R :=
    List.mem_append_left _ (mem_blks.mpr ⟨X.j, by rw [hblk]; exact List.mem_singleton_self _⟩)
  have hla := h.run.heap.rtAt.2.1
  have hbl := h.run.heap.mem_live hbn
  have hnw := (hla.2.2 _ hbl).2.1
  unfold NoWrap at hnw
  simp only at hnw
  have hst := h.at_.stat site_ok hA
  let W : BitVec 64 → Prop := fun q => site.Stk E.S E.m0 q ∨
    ∃ i, 16 * X.a ≤ i ∧ i < 16 * (X.a + X.n) ∧ q = (L X.j).h.ptr + BitVec.ofNat 64 i
  have hso : SameOutside st.data.dmem st'.data.dmem W := (hm.sameOutside_within h.at_.wf hw).mono fun q hq => by
    obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hq
    rcases List.mem_append.mp hp with hp | hp
    · exact .inl (limOk_stk site_ok h.start hst hA (limF_ok _) ⟨p, hp, b, sz, hb, h1, h2⟩)
    · obtain rfl := List.mem_singleton.mp hp
      rw [hreg] at hb
      cases hb
      simp only at h1 h2
      refine .inr ⟨q.toNat - (L X.j).h.ptr.toNat, by omega, by omega, BitVec.eq_of_toNat_eq ?_⟩
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  have hin : ∀ i, i < 16 * (X.a + X.n) → InRange (L X.j).h.ptr (16 * (L X.j).h.cap.toNat)
      ((L X.j).h.ptr + BitVec.ofNat 64 i) := fun i hi => inRange_lt (by omega)
  -- the bytes of a string in another block
  have other : ∀ t ∈ txts L ++ txtR E.dT R, ∀ b ∈ blks L ++ R, TxtIn t b →
      b ≠ ((L X.j).h.ptr, 16 * (L X.j).h.cap.toNat) → ∀ i < t.2.length, ¬W (t.1 + BitVec.ofNat 64 i) :=
    fun t ht b hb hti hne i hi hW => by
    rcases hW with hW | ⟨u, -, hu, he⟩
    · exact h.run.txt_stk h.start ht hi hW
    · exact h.run.heap.off_block (h.run.heap.mem_live hb) hbl hne (hti.byte hi) (he ▸ hin u hu)
  rw [ext_blks]
  refine h.run.write h.start hso (hm.kept_ro h.at_.wf) hm.df (fun q hq => hq.imp id fun ⟨i, _, h2, he⟩ =>
    ⟨_, hbn, he ▸ hin i h2⟩) fun t ht => ?_
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨i, hi⟩ := mem_txts.mp ht
    by_cases hij : i = X.j
    · subst hij
      have e : (L.ext X.j (newW X) X.j) = ⟨(L X.j).h, (L X.j).ws ++ newW X⟩ := by simp [Lists.ext]
      rw [e] at hi
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hi
      have hb'' : b ∈ (L X.j).blk := hb'
      rw [hblk] at hb''
      obtain rfl := List.mem_singleton.mp hb''
      have hwl : (wBytes ((L X.j).ws ++ newW X)).length = 16 * (X.a + X.n) := by
        rw [wBytes_length, List.length_append, hlen, newW_length]
        omega
      refine .inr ⟨⟨_, hbn, .self _ _ (by rw [hwl]; simp only; omega)⟩, fun u hu => ?_⟩
      simp only at hu
      have hu' : u < 16 * (X.a + X.n) := by rwa [hwl] at hu
      have hold : ((L X.j).h.ptr, wBytes (L X.j).ws) ∈ txts L ++ txtR E.dT R :=
        List.mem_append_left _ (mem_txts.mpr ⟨X.j, List.mem_map.mpr
          ⟨_, by rw [hblk]; exact List.mem_singleton_self _, rfl⟩⟩)
      simp only [wBytes_append]
      rcases Nat.lt_or_ge u (16 * X.a) with h1 | h1
      · have hlt : u < (wBytes (L X.j).ws).length := by rw [wBytes_length, hlen]; omega
        rw [List.getElem_append_left hlt, hso _ fun hW => ?_]
        · exact (h.run.heap.txt _ hold).2 u hlt
        · rcases hW with hW | ⟨v, h2, h3, he⟩
          · exact h.run.txt_stk h.start hold hlt hW
          · have e1 := toNat_add_ofNat (L X.j).h.ptr u (by omega)
            have e2 := toNat_add_ofNat (L X.j).h.ptr v (by omega)
            rw [he, e2] at e1
            omega
      · have hge : (wBytes (L X.j).ws).length ≤ u := by rw [wBytes_length, hlen]; omega
        rw [List.getElem_append_right hge]
        have hbyte := hm.mem X.ix _ _ hreg u hu'
        have hf := hb (u - 16 * X.a) (by omega)
        rw [show 16 * X.a + (u - 16 * X.a) = u by omega] at hf
        rw [hbyte]
        unfold memByte
        rw [hf]
        have hd : (u - 16 * X.a) / 8 < (newW X).length := by rw [newW_length]; omega
        have hidx : u - (wBytes (L X.j).ws).length = u - 16 * X.a := by rw [wBytes_length, hlen]; omega
        simp only [hidx]
        rw [wBytes_get _ _ (by rw [wBytes_length, newW_length]; omega) hd]
        have hd' : (u - 16 * X.a) / 8 < X.news.length := by
          have := hd
          rwa [newW, List.length_map] at this
        simp only [newW, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd', Option.getD_some]
        rfl
    · have e : (L.ext X.j (newW X) i) = L i := by simp [Lists.ext, hij]
      rw [e] at hi
      have ht' : t ∈ txts L ++ txtR E.dT R := List.mem_append_left _ (mem_txts.mpr ⟨i, hi⟩)
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hi
      have hbm : b ∈ blks L ++ R := List.mem_append_left _ (mem_blks.mpr ⟨i, hb'⟩)
      have hne : b ≠ ((L X.j).h.ptr, 16 * (L X.j).h.cap.toNat) := fun he =>
        h.dif.two i X.j hij b hb' (by rw [hblk, he]; exact List.mem_singleton_self _)
      obtain ⟨⟨b', hb1, hti⟩, -⟩ := h.run.heap.txt _ ht'
      refine .inl ⟨ht', fun u hu hW => ?_⟩
      rcases hW with hW | ⟨v, hv0, hv, he⟩
      · exact h.run.txt_stk h.start ht' hu hW
      · -- the string is not empty, so its block is `b`
        by_cases hbb : b' = ((L X.j).h.ptr, 16 * (L X.j).h.cap.toNat)
        · have h3 := hti.byte (i := 0) (by omega)
          rw [hbb] at h3
          simp only [BitVec.add_zero] at h3
          have hbl' := h.run.heap.mem_live hbm
          have hpos := (hla.2.2 b hbl').2.2.2.2.1
          exact h.run.heap.off_block hbl' hbl hne (q := b.1) (by unfold InRange; simpa using hpos) (by simpa using h3)
        · exact other _ ht' b' hb1 hti hbb u hu (.inr ⟨v, hv0, hv, he⟩)
  · have ht' : t ∈ txts L ++ txtR E.dT R := List.mem_append_right _ ht
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp ht
    refine .inl ⟨ht', other _ ht' b (List.mem_append_right _ hb')
      (.self b _ (by simp [NativeRustcX64.bytesOf])) fun he =>
        h.dif.rest X.j _ (by rw [hblk]; exact List.mem_singleton_self _) (he ▸ hb')⟩

/-! ## The call -/

omit [Host] in
/-- What a check of a walk gives. -/
theorem walkOk_elim {A : Cut2} {chk : Leaf → Bool} (h : walkOk A chk = true) :
    ∃ lv, run code jt cuts A.i A.S = some lv ∧ retsOk lv A.ret = true ∧ ∀ lf ∈ lv, chk lf = true := by
  unfold walkOk at h
  split at h
  · rename_i lv hlv
    simp only [Bool.and_eq_true] at h
    exact ⟨lv, hlv, h.1, List.all_eq_true.mp h.2⟩
  · cases h

/-- The list `j` with another header. -/
def Lists.hdr (L : Lists) (j : Fin 3) (v : VecHdr) : Lists := fun i => if i = j then ⟨v, (L j).ws⟩ else L i

omit [Host] in
theorem hdr_self (L : Lists) (j : Fin 3) (v : VecHdr) : L.hdr j v j = ⟨v, (L j).ws⟩ := by simp [Lists.hdr]

omit [Host] in
theorem hdr_ne (L : Lists) {j i : Fin 3} (v : VecHdr) (h : i ≠ j) : L.hdr j v i = L i := by simp [Lists.hdr, h]

omit [Host] in
/-- A region of a cut of the loop: the tables' buffer, or a list's. -/
theorem Lens.mem_rs {l : Lens} {r : Nat × Nat} (h : r ∈ l.rs) :
    r = (37, 624) ∨ ∃ j : Fin 3, l.r j ≠ 0 ∧ r = (31 + 2 * j, 16 * l.r j) := by
  simp only [Lens.rs, List.mem_cons, List.mem_append] at h
  rcases h with h | (h | h) | h
  · exact .inl h
  · split at h
    · cases h
    · rename_i h0
      exact .inr ⟨0, h0, List.mem_singleton.mp h⟩
  · split at h
    · cases h
    · rename_i h0
      exact .inr ⟨1, h0, List.mem_singleton.mp h⟩
  · split at h
    · cases h
    · rename_i h0
      exact .inr ⟨2, h0, List.mem_singleton.mp h⟩

omit [Host] in
/-- The values of the ghosts, from the lists' and the loop's. -/
theorem vals_of {L : Lists} {E : Ctx} {V : List (Nat × BitVec 64)} {g : Nat → BitVec 64}
    (h1 : ∀ j : Fin 3, g (30 + 2 * j) = (L j).h.cap ∧ g (31 + 2 * j) = (L j).h.ptr)
    (h2 : ∀ p ∈ E.vals ++ V, g p.1 = p.2) : ∀ p ∈ lv L ++ E.vals ++ V, g p.1 = p.2 := fun p hp => by
  rw [List.append_assoc] at hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [lv, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h1 0).1
    · exact (h1 0).2
    · exact (h1 1).1
    · exact (h1 1).2
    · exact (h1 2).1
    · exact (h1 2).2
  · exact h2 p hp

/-- **`do_reserve_and_handle` on the list `j`**: the list has another header, with room for the new entries, or the run
is at the stop of a failed allocation. -/
theorem reserve_step {Sr : Nat} (hp : NativeRustcX64.Placed code E.k)
    (hres : ProverAsm.Runtime.X64.ReserveVerifier.ReserveAllocSpec E.rt Sr 16) (hSr : Sr ≤ E.S) {l : Lens}
    (h : Sta E X.res L R V g σ st) (hA : site.IsCut X.res l.rs) (hB : site.IsCut X.ret l.rs) (hz : l.r X.j = 0)
    (hf : Fits l L) (hla : l.n X.j = X.a) (hroom : (L X.j).h.cap.toNat < X.a + X.n) (hsm : X.a + X.n < 2 ^ 50)
    (hh : ∃ r ∈ site.dirt, r.1 ≤ X.hdr ∧ X.hdr + 16 ≤ r.2) (hV : V.map (·.1) = gsT)
    (hok : (walkOk X.res fun lf => lf.stop == .call ProverAsm.Runtime.X64.ReserveVerifier.reserveSym X.ret.i &&
      lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.ptr 0 X.hdr) && lf.S.reg .rsi == some (.lit X.a) &&
      lf.S.reg .rdx == some (.lit X.n) && lf.S.reg .rcx == some (.lit 16) && (List.range 8).all (fun i =>
        findWrite 0 (X.hdr + i) (lf.S.mem ++ lf.S.known) == some (.var (30 + 2 * X.j), i) &&
        findWrite 0 (X.hdr + 8 + i) (lf.S.mem ++ lf.S.known) == some (.var (31 + 2 * X.j), i)) &&
      writesWithin lf.S (limF site) &&
      callOk2 [] [] [(0, X.hdr, 30 + 2 * X.j), (0, X.hdr + 8, 31 + 2 * X.j)] X.res X.ret X.ret.rs.length lf.S
        (limF site) [(0, X.hdr, X.hdr + 16)] []) = true) :
    Eventually (step1 Host.exe) (fun st' => (∃ g' σ' v, X.a + X.n ≤ v.cap.toNat ∧
      Sta E X.ret (L.hdr X.j v) R V g' σ' st') ∨ AllocStop st') st := by
  obtain ⟨lv', hw, hret, hc⟩ := walkOk_elim hok
  have h0 := h.start
  have hst := h.at_.stat site_ok hA
  obtain ⟨hws, hle, -⟩ := hf X.j
  rw [hla] at hws hle
  refine h.at_.cases hp hw (retsOk_ret hret) [] (fun c hc => absurd hc List.not_mem_nil)
    fun lf hlf _ st1 ⟨hm, _, hpc⟩ => ?_
  have hlc := hc lf hlf
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hlc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hstop, hsp⟩, hdi⟩, hsi⟩, hdx⟩, hcx⟩, hhdr⟩, hwr⟩, hcall⟩ := hlc
  rw [hstop] at hpc
  have hr1 := h.run.leaf site_ok h0 h.at_ hA hm (limF_ok _) hwr
  have hrsp := h.at_.rsp0 site_ok hA hm hsp
  have hca := CallAt.of_base site_ok h0 hSr hrsp
  have hreg0 : (X.res.envAt E.k g st.data).regions[0]? = some (site.base E.m0, site.size) := by
    show (X.res.regions g)[0]? = _
    rw [Cut.regions_get, hA.rs]
    show some (g 17, site.size) = _
    rw [hst.base]
  have hb0 : (X.res.envAt E.k g st.data).base 0 = site.base E.m0 := Env.base_eq hreg0
  have hrdi : reg st1.data .rdi = site.base E.m0 + BitVec.ofNat 64 X.hdr := by
    refine (hm.regs _ _ hdi).trans ?_
    show (X.res.envAt E.k g st.data).base 0 + BitVec.ofInt 64 (X.hdr : Int) = _
    rw [hb0, BitVec.ofInt_natCast]
  have hdx1 : (reg st1.data .rdx).toNat = X.n := by
    rw [show reg st1.data .rdx = BitVec.ofNat 64 X.n from hm.regs _ _ hdx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hsi1 : (reg st1.data .rsi).toNat = X.a := by
    rw [show reg st1.data .rsi = BitVec.ofNat 64 X.a from hm.regs _ _ hsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨r0, hr0, hr1a, hr1b⟩ := hh
  have hsz := site_ok.dirt r0 hr0
  have htop := h0.top
  have hlow := h0.lowB
  -- the header's bytes
  have hhb : ∀ u < 16, (site.base E.m0 + BitVec.ofNat 64 X.hdr + BitVec.ofNat 64 u).toNat =
      (site.base E.m0).toNat + X.hdr + u := fun u hu => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  have hhs : ∀ q, InRange (reg st1.data .rdi) 16 q → site.Stk E.S E.m0 q := fun q hq => by
    rw [hrdi] at hq
    obtain ⟨u, hu, rfl⟩ := exists_off (b := (_, 16)) hq
    have := hhb u hu
    exact ⟨⟨by omega, by omega⟩, .inr ⟨r0, hr0, by omega, by omega⟩⟩
  have hwd : ∀ o j', o + 8 ≤ 16 → (∀ i < 8, findWrite 0 (X.hdr + o + i) (lf.S.mem ++ lf.S.known) =
      some (.var j', i)) → WordAt st1.data.dmem (reg st1.data .rdi + BitVec.ofNat 64 o) 8 (g j').toNat :=
    fun o j' ho hby => ProverAsm.Runtime.wordAt_of_digits (BitVec.isLt _) fun i hi => by
      have hx := hm.withKnownMemory.mem 0 _ _ hreg0 (X.hdr + o + i) (by omega)
      rw [hrdi, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc, hx]
      unfold memByte
      rw [show ({lf.S with mem := lf.S.mem ++ lf.S.known} : SState).mem = lf.S.mem ++ lf.S.known from rfl, hby i hi]
      show some (byteOf (g j') i) = _
      rw [byteOf, Nat.pow_mul]
  have hraw : RawVecAt st1.data.dmem (reg st1.data .rdi) (L X.j).h := by
    obtain ⟨e1, e2⟩ := Sta.ptr h.vals X.j
    rw [← e1, ← e2]
    refine ⟨?_, hwd 8 _ (by decide) fun i hi => (hhdr i hi).2⟩
    have := hwd 0 (30 + 2 * X.j) (by decide) fun i hi => (hhdr i hi).1
    rwa [show reg st1.data .rdi + BitVec.ofNat 64 0 = reg st1.data .rdi from BitVec.add_zero _] at this
  have hbl : ∀ b ∈ (L X.j).h.block 16, b ∈ σ.live := fun b hb =>
    hr1.heap.mem_live (List.mem_append_left _ (mem_blks.mpr ⟨X.j, hb⟩))
  have hla1 := hr1.heap.rtAt.2.1
  have hnwh : NoWrap (reg st1.data .rdi) 16 := by
    have := hhb 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold NoWrap
    rw [hrdi, this]
    omega
  have hstk : NoWrap (rspOf st1.data - BitVec.ofNat 64 Sr) (Sr + 8) := by
    have h1 := hca.low
    have h2 := hca.top
    unfold NoWrap
    rw [Fragment.sub_toNat h1]
    omega
  have hpre : ReservePreFor 16 8 false E.rt Sr σ (L X.j).h st1.data := by
    refine ⟨hr1.df, hr1.pre h0 hca, hraw, by rw [hsi1]; exact hle, fun b hb => ?_, fun hx => absurd hx (by decide),
      ⟨fun r hr => ?_, ?_⟩, fun q ⟨r, hr, hq⟩ => ?_, fun l hl i hi hq => ?_⟩
    · have := hla1.2.2 b (hbl b hb)
      exact ⟨hbl b hb, this.1, this.2.1⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hnwh
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hstk
      · exact (hla1.2.2 r (hbl r hr)).2.1
    · refine List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun r hr => ?_, ?_⟩⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · have e1 := hhb 0 (by decide)
          rw [BitVec.add_zero] at e1
          have e2 := hca.low
          have hge : 8 ≤ X.hdr := by
            have : ∀ r ∈ site.dirt, 8 ≤ r.1 := by decide
            exact Nat.le_trans (this r0 hr0) hr1a
          unfold Apart
          show _ ∨ (rspOf st1.data - BitVec.ofNat 64 Sr).toNat + (Sr + 8) ≤ _
          rw [Fragment.sub_toNat e2, hrdi, e1, hrsp]
          rw [hrsp] at e2
          omega
        · have hx := hla1.2.2 r (hbl r hr)
          refine Fragment.apart_of_disjoint (by decide) hx.2.2.2.2.1 hnwh hx.2.1 fun q hq hq' => ?_
          exact (hr1.far (h0.stk q (hhs q hq).1).1).2.2 r (hbl r hr) hq'
      · have hx := hla1.2.2 r (hbl r hr)
        refine (Fragment.apart_of_disjoint hx.2.2.2.2.1 (by omega) hx.2.1 hstk fun q hq hq' => ?_).symm
        obtain ⟨u, hu, rfl⟩ := exists_off hq
        exact hr1.off_stack h0 hca (hbl r hr) hu hq'
      · unfold VecHdr.block
        split
        · exact .nil
        · exact List.pairwise_singleton _ _
    · obtain rfl := List.mem_singleton.mp hr
      exact (hr1.far (h0.stk q (hhs q hq).1).1).2.1
    · exact (h0.stk _ (hhs _ hq).1).2 l hl i hi rfl
  have hfit : ProverAsm.Runtime.X64.ReserveVerifier.GrowFits 16 (L X.j).h st1.data := by
    unfold ProverAsm.Runtime.X64.ReserveVerifier.GrowFits
    rw [hsi1, hdx1]
    omega
  have hcx1 : (reg st1.data .rcx).toNat = 16 := by
    rw [show reg st1.data .rcx = BitVec.ofNat 64 16 from hm.regs _ _ hcx]
    rfl
  -- the run's other blocks
  let js := (List.finRange 3).filter (· ≠ X.j)
  have hjs : ∀ i, i ∈ js ↔ i ≠ X.j := fun i => by simp [js]
  let N := js.flatMap (fun i => (L i).blk) ++ R
  let T := js.flatMap (fun i => (L i).txt) ++ txtR E.dT R
  have hN : ∀ b, b ∈ N ↔ (∃ i, i ≠ X.j ∧ b ∈ (L i).blk) ∨ b ∈ R := fun b => by
    simp only [N, List.mem_append, List.mem_flatMap, hjs]
  have hbk : ∀ {x : Lst} {b : Blk}, b ∈ x.blk → 2 * x.ws.length ≤ 4 * x.h.cap.toNat → 8 * x.ws.length ≤ b.2 :=
    fun {x b} hb hx => by
    unfold Lst.blk VecHdr.block at hb
    split at hb
    · cases hb
    · obtain rfl := List.mem_singleton.mp hb
      simp only
      omega
  refine call_leafS hpc (hres σ (L X.j).h) ⟨⟨hpre, hcx1⟩, hfit⟩ (fun st2 hpc2 hsp2 hq => ?_)
    fun st2 hs2 => .done _ (.inr (hs2.2 trivial))
  obtain ⟨σ', v', g1, g2, g3, g4, g5, g6⟩ := hr1.grow h0 hca (N := N) (T := T) (ws := (L X.j).ws) hq hhs
    (fun b => by
      rw [List.mem_append, mem_blks, hN]
      constructor
      · rintro (⟨i, hb⟩ | hb)
        · by_cases hi : i = X.j
          · exact .inl (hi ▸ hb)
          · exact .inr (.inl ⟨i, hi, hb⟩)
        · exact .inr (.inr hb)
      · rintro (hb | ⟨i, _, hb⟩ | hb)
        · exact .inl ⟨X.j, hb⟩
        · exact .inl ⟨i, hb⟩
        · exact .inr hb)
    (fun b hb hbn => ((hN b).mp hbn).elim (fun ⟨i, hi, hb'⟩ => h.dif.two i X.j hi b hb' hb) (h.dif.rest X.j b hb))
    (by rw [hsi1]; exact hws) (fun b hb => List.mem_append_left _ (mem_txts.mpr ⟨X.j, List.mem_map.mpr ⟨b, hb, rfl⟩⟩))
    (fun hz => by rw [hsi1]; rw [hz] at hle; exact Nat.le_zero.mp hle) (fun c hc => by omega) fun t ht => by
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨i, hi, hti⟩ := List.mem_flatMap.mp ht
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hti
        refine ⟨List.mem_append_left _ (mem_txts.mpr ⟨i, hti⟩), b, (hN b).mpr (.inl ⟨i, (hjs i).mp hi, hb⟩),
          .self b _ ?_⟩
        rw [wBytes_length]
        have := hf i
        exact hbk hb (by omega)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
        exact ⟨List.mem_append_right _ ht, b, (hN b).mpr (.inr hb), .self b _ (by simp [NativeRustcX64.bytesOf])⟩
  rw [hsi1, hdx1] at g1
  have hrun2 : Run site E.rt E.S E.σ0 E.m0 [] (blks (L.hdr X.j v') ++ R) (txts (L.hdr X.j v') ++ txtR E.dT R) σ'
      st2.data := g6.congr (fun b => by
      rw [List.mem_append, List.mem_append, mem_blks, hN]
      constructor
      · rintro (⟨i, hb⟩ | hb)
        · by_cases hi : i = X.j
          · rw [hi, hdr_self] at hb
            exact .inl hb
          · rw [hdr_ne L v' hi] at hb
            exact .inr (.inl ⟨i, hi, hb⟩)
        · exact .inr (.inr hb)
      · rintro (hb | ⟨i, hi, hb⟩ | hb)
        · exact .inl ⟨X.j, by rw [hdr_self]; exact hb⟩
        · exact .inl ⟨i, by rw [hdr_ne L v' hi]; exact hb⟩
        · exact .inr hb) fun t ht => by
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨i, hi⟩ := mem_txts.mp ht
        by_cases hij : i = X.j
        · rw [hij, hdr_self] at hi
          exact List.mem_append_left _ hi
        · rw [hdr_ne L v' hij] at hi
          exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, (hjs i).mpr hij, hi⟩))
      · exact List.mem_append_right _ (List.mem_append_right _ ht)
  have hsv : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := by
    obtain ⟨_, _, hx, -⟩ := hq
    exact hx.1.1
  have hdf : Differ (L.hdr X.j v') R := by
    refine ⟨fun i i' hii b hb hb' => ?_, fun i b hb hbR => ?_, h.dif.nodup⟩
    · by_cases hi : i = X.j
      · rw [hi, hdr_self] at hb
        have hi' : i' ≠ X.j := fun he => hii (hi.trans he.symm)
        rw [hdr_ne L v' hi'] at hb'
        exact g5 b hb ((hN b).mpr (.inl ⟨i', hi', hb'⟩))
      · rw [hdr_ne L v' hi] at hb
        by_cases hi' : i' = X.j
        · rw [hi', hdr_self] at hb'
          exact g5 b hb' ((hN b).mpr (.inl ⟨i, hi, hb⟩))
        · rw [hdr_ne L v' hi'] at hb'
          exact h.dif.two i i' hii b hb hb'
    · by_cases hi : i = X.j
      · rw [hi, hdr_self] at hb
        exact g5 b hb ((hN b).mpr (.inr hbR))
      · rw [hdr_ne L v' hi] at hb
        exact h.dif.rest i b hb hbR
  refine .done _ (.inl ⟨_, σ', v', g1, h0, retC (Sr := Sr) (bs := (L X.j).h.block 16)
    (clim := [(0, X.hdr, X.hdr + 16)]) site_ok h0 hSr h.at_ hA hB hm hr1 hrsp hbl (g4.mono fun q hq' => ?_) hsv hrun2
    (fun r hr => ?_) hpc2 hsp2 ?_ hcall, hrun2, hdf, vals_of (fun i => ?_) (fun p hp' => ?_), h.tbl⟩)
  · refine hq'.imp_right (Or.imp_right (Or.imp_right (Or.imp_left fun hx => ?_)))
    rw [hrdi] at hx
    obtain ⟨u, hu, rfl⟩ := exists_off (b := (_, 16)) hx
    have := hhb u hu
    exact ⟨_, List.mem_singleton_self _, _, _, hreg0, by simp only; omega, by simp only; omega⟩
  · refine .inl ?_
    rcases Lens.mem_rs hr with rfl | ⟨i, hi, rfl⟩
    · refine ⟨E.blk, hr1.heap.mem_live (List.mem_append_right _ h.tbl.1), fun hb => h.dif.rest X.j _ hb h.tbl.1,
        fun u hu => ?_⟩
      have e : g 37 = E.tb := h.vals _ (List.mem_append_left _ (List.mem_append_right _ (by simp [Ctx.vals])))
      show InRange _ _ (g 37 + _)
      rw [e]
      have := h.tbl.2
      exact inRange_lt (by simp only [Ctx.blk] at hu ⊢; omega)
    · have hij : i ≠ X.j := fun he => hi (he ▸ hz)
      have hfi := hf i
      have hbi : (L i).blk = [((L i).h.ptr, 16 * (L i).h.cap.toNat)] := blk_mem (by omega)
      refine ⟨((L i).h.ptr, 16 * (L i).h.cap.toNat), hr1.heap.mem_live (List.mem_append_left _
        (mem_blks.mpr ⟨i, by rw [hbi]; exact List.mem_singleton_self _⟩)), fun hb => h.dif.two i X.j hij _
        (by rw [hbi]; exact List.mem_singleton_self _) hb, fun u hu => ?_⟩
      show InRange _ _ (g (31 + 2 * i) + _)
      rw [(Sta.ptr h.vals i).2]
      exact inRange_lt (by simp only at hu ⊢; omega)
  · simp only [limOk, List.all_cons, List.all_nil, Bool.and_true, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
    exact .inr ⟨r0, hr0, hr1a, hr1b⟩
  · -- the lists' ghosts
    have hword : ∀ o, (X.res.envAt E.k g st.data).base 0 + BitVec.ofNat 64 (X.hdr + o) =
        reg st1.data .rdi + BitVec.ofNat 64 o := fun o => by
      rw [hb0, hrdi, BitVec.add_assoc, ← BitVec.ofNat_add]
    by_cases hi : i = X.j
    · subst hi
      rw [hdr_self]
      constructor
      · have e : gC [] [] [(0, X.hdr, 30 + 2 * (X.j : Nat)), (0, X.hdr + 8, 31 + 2 * (X.j : Nat))]
            (X.res.envAt E.k g st.data) st2.data (30 + 2 * X.j) =
            word st2.data.dmem ((X.res.envAt E.k g st.data).base 0 + BitVec.ofNat 64 X.hdr) := by simp [gC]
        rw [e, show X.hdr = X.hdr + 0 from rfl, hword 0]
        exact word_eq (by rw [show _ + BitVec.ofNat 64 0 = _ from BitVec.add_zero _]; exact g3.1)
      · have e : gC [] [] [(0, X.hdr, 30 + 2 * (X.j : Nat)), (0, X.hdr + 8, 31 + 2 * (X.j : Nat))]
            (X.res.envAt E.k g st.data) st2.data (31 + 2 * X.j) =
            word st2.data.dmem ((X.res.envAt E.k g st.data).base 0 + BitVec.ofNat 64 (X.hdr + 8)) := by
          have : (30 + 2 * (X.j : Nat) == 31 + 2 * (X.j : Nat)) = false := beq_false_of_ne (by omega)
          simp [gC, List.find?, this]
        rw [e, hword 8]
        exact word_eq g3.2
    · rw [hdr_ne L v' hi]
      have hne : (i : Nat) ≠ X.j := fun he => hi (Fin.ext he)
      have key : ∀ m, m ≠ 30 + 2 * (X.j : Nat) → m ≠ 31 + 2 * (X.j : Nat) →
          gC [] [] [(0, X.hdr, 30 + 2 * (X.j : Nat)), (0, X.hdr + 8, 31 + 2 * (X.j : Nat))]
            (X.res.envAt E.k g st.data) st2.data m = g m := fun m h1 h2 => by
        simp only [gC, List.find?, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)]
        rfl
      rw [key _ (by omega) (by omega), key _ (by omega) (by omega)]
      exact Sta.ptr h.vals i
  · have hm36 : 36 ≤ p.1 := by
      rcases List.mem_append.mp hp' with hp' | hp'
      · simp only [Ctx.vals, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl | rfl <;> decide
      · have : p.1 ∈ gsT := hV ▸ List.mem_map_of_mem hp'
        have hx : ∀ x ∈ gsT, 36 ≤ x := by decide
        exact hx _ this
    have hj3 := X.j.isLt
    have h1 : p.1 ≠ 30 + 2 * (X.j : Nat) := by omega
    have h2 : p.1 ≠ 31 + 2 * (X.j : Nat) := by omega
    simp only [gC, List.find?, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)]
    exact h.vals p (by rw [List.append_assoc]; exact List.mem_append_right _ hp')

/-! ## The extension -/

/-- **The lists' states at an extension's cuts**, from `ls` before it: the same but for the list `j`. -/
def lensAt (ls l : Lens) (j : Fin 3) (n r : Nat) : Prop :=
  ∀ i, l.n i = (if i = j then n else ls.n i) ∧ l.r i = if i = j then r else ls.r i

/-- **An extension of a list.** -/
theorem ext_run {Sr : Nat} (hp : NativeRustcX64.Placed code E.k)
    (hres : ProverAsm.Runtime.X64.ReserveVerifier.ReserveAllocSpec E.rt Sr 16) (hSr : Sr ≤ E.S)
    (h : Sta E X.src L R V g σ st) (hA : site.IsCut X.src rsA) {ls ly lr lg ln : Lens} (hf : Fits ls L)
    (hy : site.IsCut X.yes (ly.rs ++ [])) (hr : site.IsCut X.res (lr.rs ++ [])) (ht : site.IsCut X.ret lr.rs)
    (hg : site.IsCut X.got (lg.rs ++ [])) (hx : site.IsCut X.nxt (ln.rs ++ [])) (hla : ls.n X.j = X.a)
    (h1 : lensAt ls ly X.j X.a (X.a + X.n)) (h2 : lensAt ls lr X.j X.a 0) (h3 : lensAt ls lg X.j X.a (X.a + X.n))
    (h4 : lensAt ls ln X.j (X.a + X.n) (X.a + X.n)) (hn : 0 < X.n) (hsm : X.a + X.n < 2 ^ 50)
    (hh : ∃ r ∈ site.dirt, r.1 ≤ X.hdr ∧ X.hdr + 16 ≤ r.2) (hV : V.map (·.1) = gsT) {bad : List (SBool × Bool)}
    (hbad : ∀ c ∈ bad, c.1.eval (X.src.envAt E.k g st.data) ≠ c.2) (hok : X.ok bad = true) :
    Eventually (step1 Host.exe) (fun st' => (∃ g' σ' v, X.a + X.n ≤ v.cap.toNat ∧
      Sta E X.nxt ((L.hdr X.j v).ext X.j (newW X)) R V g' σ' st' ∧ Fits ln ((L.hdr X.j v).ext X.j (newW X))) ∨
      AllocStop st') st := by
  simp only [Ext.ok, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩ := hok
  have hkV : ∀ {σs : List (Nat × Sym)} {A B : Cut2} {Sy : SState} {lim : List (Nat × Nat × Nat)},
      edgeC σs A B Sy lim Ext.js = true →
      edgeC σs A B Sy lim gs0 = true ∧ (V.map (·.1)).all (keepG σs A) = true := fun {σs A B Sy lim} he => by
    simp only [edgeC, Bool.and_eq_true] at he ⊢
    obtain ⟨he1, he2⟩ := he
    rw [Ext.js, List.all_append, Bool.and_eq_true] at he2
    exact ⟨⟨he1, he2.1⟩, by rw [hV]; exact he2.2⟩
  have hfa := hf X.j
  rw [hla] at hfa
  -- the writes
  have fill : ∀ {A : Cut2} {rsA : List (Nat × Nat)} {L' : Lists} {g' σ' st'}, site.IsCut A rsA →
      Sta E A L' R V g' σ' st' → (∀ i, i ≠ X.j → L' i = L i) → (L' X.j).ws = (L X.j).ws →
      X.a + X.n ≤ (L' X.j).h.cap.toNat → X.fillOk A = true → Eventually (step1 Host.exe) (fun st2 =>
        ∃ g2, Sta E X.nxt (L'.ext X.j (newW X)) R V g2 σ' st2 ∧ Fits ln (L'.ext X.j (newW X))) st' := by
    intro A rsA' L' g' σ' st' hAc hS hne hws hcap hfo
    simp only [Ext.fillOk, Bool.and_eq_true, beq_iff_eq] at hfo
    obtain ⟨hrs, hfo⟩ := hfo
    obtain ⟨lv', hw, hret, hc⟩ := walkOk_elim hfo
    refine hS.at_.cases hp hw (retsOk_ret hret) [] (fun c hc => absurd hc List.not_mem_nil)
      fun lf hlf _ st1 ⟨hm, _, hpc⟩ => ?_
    have hlc := hc lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hlc
    obtain ⟨⟨⟨hstop, hwr⟩, hed⟩, hby⟩ := hlc
    rw [hstop] at hpc
    obtain ⟨he1, he2⟩ := hkV hed
    have hrun := fill_run hS hAc hrs hm hwr hby (by rw [hws]; exact hfa.1) hcap hn
    have hfit : Fits ln (L'.ext X.j (newW X)) := fun i => by
      obtain ⟨q1, q2⟩ := h4 i
      rw [ext_h, q1, q2]
      by_cases hi : i = X.j
      · subst hi
        simp only [ite_true]
        refine ⟨?_, hcap, hcap⟩
        simp only [Lists.ext, ite_true, List.length_append, hws, newW_length, hfa.1]
        omega
      · simp only [hi, ite_false]
        have e : L'.ext X.j (newW X) i = L i := by simp [Lists.ext, hi, hne i hi]
        rw [e, hne i hi]
        exact hf i
    exact .done _ ⟨_, hS.edge (rsB := []) (X := []) hAc hx hm hpc he1 hrun (fun i => ext_h ..) hfit (hS.keepV he2)
      (fun p hp => absurd hp List.not_mem_nil) .nil rfl, hfit⟩
  have hLself : L.hdr X.j (L X.j).h = L := by
    funext i
    by_cases hi : i = X.j
    · subst hi
      rw [hdr_self]
    · rw [hdr_ne L _ hi]
  obtain ⟨lv', hw, hret, hc⟩ := walkOk_elim o1
  refine h.at_.cases hp hw (retsOk_ret hret) bad hbad fun lf hlf hnb st1 ⟨hm, hco, hpc⟩ => ?_
  have hlc := hc lf hlf
  rw [Bool.or_eq_true, Bool.or_eq_true] at hlc
  have hev : ∀ y, (X.full, y) ∈ lf.conds → (y = true ↔ (L X.j).h.cap.toNat < X.a + X.n) := fun y hy => by
    have := condsOk_mem hco hy
    simp only at this
    rw [← this, full_eval (c := (L X.j).h.cap) (Sta.ptr h.vals X.j).1 hfa.2.1 (by omega), decide_eq_true_eq]
    have := hfa.2.1
    omega
  rcases hlc with (hlc | hlc) | hlc
  · obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp hlc
    exact absurd (List.contains_iff_mem.mp hc2) (hnb c hc1)
  · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hlc
    obtain ⟨⟨⟨hstop, hcond⟩, hwr⟩, hed⟩ := hlc
    rw [hstop] at hpc
    obtain ⟨he1, he2⟩ := hkV hed
    have hcap : X.a + X.n ≤ (L X.j).h.cap.toNat := Nat.le_of_not_lt ((hev _ hcond).not.mp (by decide))
    have hfit : Fits ly L := fun i => by
      obtain ⟨q1, q2⟩ := h1 i
      rw [q1, q2]
      by_cases hi : i = X.j
      · subst hi
        simp only [ite_true]
        exact ⟨hfa.1, hfa.2.1, hcap⟩
      · simp only [hi, ite_false]
        exact hf i
    have hS := h.edge (rsB := []) (X := []) hA hy hm hpc he1 (h.run.leaf site_ok h.start h.at_ hA hm (limF_ok _) hwr)
      (fun _ => rfl) hfit (h.keepV he2) (fun p hp => absurd hp List.not_mem_nil) .nil rfl
    refine (fill hy hS (fun _ _ => rfl) rfl hcap o6).mono fun st2 ⟨g2, r1, r2⟩ => .inl ⟨g2, _, (L X.j).h, hcap, ?_, ?_⟩
    · rw [hLself]
      exact r1
    · rw [hLself]
      exact r2
  · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hlc
    obtain ⟨⟨⟨hstop, hcond⟩, hwr⟩, hed⟩ := hlc
    rw [hstop] at hpc
    obtain ⟨he1, he2⟩ := hkV hed
    have hroom := (hev _ hcond).mp rfl
    have hfit : Fits lr L := fun i => by
      obtain ⟨q1, q2⟩ := h2 i
      rw [q1, q2]
      by_cases hi : i = X.j
      · subst hi
        simp only [ite_true]
        exact ⟨hfa.1, hfa.2.1, Nat.zero_le _⟩
      · simp only [hi, ite_false]
        exact hf i
    have hS := h.edge (rsB := []) (X := []) hA hr hm hpc he1 (h.run.leaf site_ok h.start h.at_ hA hm (limF_ok _) hwr)
      (fun _ => rfl) hfit (h.keepV he2) (fun p hp => absurd hp List.not_mem_nil) .nil rfl
    have hr' : site.IsCut X.res lr.rs := by rwa [List.append_nil] at hr
    refine (reserve_step hp hres hSr hS hr' ht (by rw [(h2 X.j).2]; simp) hfit (by rw [(h2 X.j).1]; simp) hroom hsm hh
      hV o2).bind fun st2 hq => ?_
    rcases hq with ⟨g2, σ2, v, hv, hS2⟩ | hq
    swap
    · exact .done _ (.inr hq)
    obtain ⟨he3, he4⟩ := hkV o3
    have hfit2 : Fits lg (L.hdr X.j v) := fun i => by
      obtain ⟨q1, q2⟩ := h3 i
      rw [q1, q2]
      by_cases hi : i = X.j
      · subst hi
        rw [hdr_self]
        simp only [ite_true]
        exact ⟨hfa.1, by omega, hv⟩
      · rw [hdr_ne L v hi]
        simp only [hi, ite_false]
        exact hf i
    have hS3 := hS2.edge (st' := st2) (rsB := []) (X := []) ht hg hS2.at_.m (by
      rw [← beq_iff_eq.mp o4]; exact hS2.at_.pc) he3 hS2.run (fun _ => rfl) hfit2 (hS2.keepV he4)
      (fun p hp => absurd hp List.not_mem_nil) .nil rfl
    exact (fill hg hS3 (fun i hi => hdr_ne L v hi) (by rw [hdr_self]) (by rw [hdr_self]; exact hv) o7).mono
      fun st3 ⟨g3, r1, r2⟩ => .inl ⟨g3, σ2, v, hv, r1, r2⟩

end

end

end ProverAsm.Layout.X64.Sources
