import OMAReductions.R_oeis_a308621_R1

-- Credit: @prathameshnium. Store a, c and d only. Recover b by
-- binary search for the largest triangular number at most the remainder.
namespace TriCert

def tri (b : ℕ) := b * (b + 1) / 2

def search (n : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | k + 1, b =>
    let x := b + 2 ^ k
    search n k (if tri x ≤ n then x else b)

def record (i : ℕ) := 0x982b3f1753e85cc2f65d30261e0a52ab80d81a5b7166c06c822ca84929136e06cbe16c8655c260501c16d9e159a3e7143615c58bf1e539681e6fac898af9b1d7fb81e60afed0859236812af28d9513f7ceb36cdcac40ffcf6bad1844c34dc32d9a1b570b219ae695089c533e739e3406202488b5b453c7ebba9cf302efaf15724a03a524b57e9038266057022b33af53f86441b68b4b485ffb9df2c3af57d3200d8535ea0fb0a5d2f6d8bcca0989408cbf044bb923896fd127622df79419ed2ddb78724cad820cf10d32ec7df2f9a79a2b4b6fd906ea8b13270e86da3656e8465c352104db8b3a4e7b5a15a2132dd9c46468b8cfbe201ea30fd504923e4cd6b3e2fbad8d4d53afe15a3040ed87e72b4f1af4f50b99e28c41cd048760a08b716a95bf71c5b08aa17659a9825e143413e641daa05c029ff530b3a089fef714656085fb0f1329d508698a43f5a714fcecd58b1d2e2a4a5362d92cd2689a40e20ebabfd4a674d4cb80f2b4afc5d61231d7995c98a0def021e10884c5d3d44bc1ae1d611dffa2a5cadfaec4d1de5deda32b4831b8b4a67f75652d9d6ac88535ad53110107f09f6248ecfdda6bfac76cf9813eabf4b2f04029b68e6b28c4c532abff0254a58aa40bb3def91349e6a477ab3be38ae9e6bad7c7fc3c7f739ee1c1cc4ab9b6235fac81f520f39e4f6c0dcdb404469c5388e2b540756aba4335f6a9ac0b2b8c7c2ec9ecd5961b870dede550f3a704466259b1b7881cc79ea64a80f1e21169b41e3e53e9ec9bfc6b42177bb87dec3eaf19d1812c906a7509e3fb11f45290173f9739379185d790b4fb530485c2f0dbcf8bde465549d2cef7f8f6011aa8cd763e1ca6fd2de2f77452ef00d0d4a615df197ee57459cfba61885d38c8a55b9dc9efb11251fbef4c122ae1d4a628cf4fbea472638cd7349fc8344fcda37be06d98b8a1babe0e16adce6e8b309db9e2a5fa4492925c9b1845499e3c1d35314c21f19b4b95700ea4258ce3fa7429c884fdb8980ea3125e128368e81ae4ed524b1913011e5509aaf73377e9b7ad2c71d7f4891271f63ca523d18d1d4ff2c7c236f41533be18f21e117ca8b461a848c936d3630f217c8d491d736cdc5137e22dad52643b65a6572ce8ec85d73a804cb46e693aa621121e9773251ea2df0475e8319a7b31bc319357b3ad7292a606c319f61e9bf05526c8198fb66232b7b04df5289a1d1a57f7a6351785072b8e9c77e7a6af09a5820fa5e20714672e4f5fedfc161c2b0727e32fc9c4003e041b6f60bb6340a546dd8b31df39ae6e7427e0ca78d024af23c85ca41aae5d8cc56d2ae828a006445b7a6f7db727d2744f8e8a2b8d10ea41efe513e4a7b79ac38b081007e57c4e00 / 224 ^ i % 224

def power (r : ℕ) := 2 ^ (r / 16 % 10) * 5 ^ (3 * (r / 160))

def second (i : ℕ) :=
  search (i + 1 - tri (record i % 16) - power (record i)) 6 0

def test (i : ℕ) : Bool :=
  decide (i + 1 = tri (record i % 16) + tri (second i) + power (record i))

set_option maxHeartbeats 4000000 in
theorem checked : (List.range 1000).all test = true := by decide +kernel

end TriCert

open TriCert

theorem OMA.solution : OMA.R_oeis_a308621_R1.H1 := by
  rintro (_ | i) hp hi
  · omega
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr (by omega))
  exact ⟨record i % 16, second i, record i / 16 % 10,
    record i / 160, of_decide_eq_true h⟩
